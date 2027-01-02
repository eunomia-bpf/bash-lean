import BashLean.Parser.Redirect

namespace BashLean.Parser
open BashLean.Syntax

private def assignOp? : P (Option AssignOp) := do
  if ← eatJoined "+=" then return some .append
  if ← eat "=" then return some .set
  return none

private def arrayElement (read : ReadParts) : P (ArrayElement Word) := do
  let s ← get
  if ← eat "[" then
    let key ← word read .operand "]"
    if ← eat "]" then
      if let some op ← assignOp? then
        return .keyed key op (← word read .normal "" true)
    set s
  return .plain (← word read)

private def arrayValue (read : ReadParts) : P (AssignValue Word) := do
  let mut elems := #[]
  for _ in [:(← remaining)] do
    linebreak read
    if ← eat ")" then return .array elems.toList
    elems := elems.push (← arrayElement read)
  syntaxError "unterminated array"

def assignment? (read : ReadParts) (head : Bool) : P (Option SimplePart) := do
  let s ← get
  if !nameStart s.char then return none
  let name ← takeJoinedWhile nameChar
  let i ← position
  let mut sub := none
  if (← peek) == '[' then
    let .ok (some idx, t) := (subscript read).run (← get) | set s; return none
    set t
    let w : Word := ⟨⟨i + 1, t.pos - i - 2⟩, match idx with
      | .index key => key | .all _ => []⟩
    sub := some (match idx with | .index _ => .index w | .all m => .all m)
  let some op ← assignOp? | set s; return none
  modify Cursor.skipContinuations
  if !head && (← peek) != '(' then set s; return none
  let value ← if ← eat "(" then arrayValue read else .scalar <$> word read .normal "" true
  return some (.assignment ⟨← spanFrom s.pos, name, sub, op, value⟩)

def simple (read : ReadParts) : P Command := do
  let mut parts := #[]
  let mut head := true
  let mut assignmentArgs := false
  let mut endPos ← position
  for _ in [:(← remaining) + 1] do
    spaces
    if !parts.isEmpty then expandAlias head
    if let some r ← redirect? read then
      parts := parts.push (.redirection r)
    else
      if (← get).done || (← get).operator.isSome then break
      let binding ← if head || assignmentArgs then assignment? read head else pure none
      if let some part := binding then parts := parts.push part
      else
        if head then
          -- Bash assignment builtins allow parentheses in assignment arguments.
          assignmentArgs := ["declare", "typeset", "local", "readonly", "export", "let"].contains (← token)
        parts := parts.push (.word (← word read))
        head := false
    endPos ← position
  let x :: xs := parts.toList | syntaxError "expected command"
  modify fun s => { s with pos := endPos }
  return .simple ⟨x, xs⟩

def unary? : String → Option UnaryTest
  | "-a" => some .existsA | "-e" => some .existsE | "-b" => some .blockDevice
  | "-c" => some .charDevice | "-d" => some .directory | "-f" => some .regular
  | "-g" => some .setGroupId | "-h" => some .symlinkH | "-L" => some .symlinkL
  | "-k" => some .sticky | "-p" => some .fifo | "-r" => some .readable
  | "-s" => some .nonemptyFile | "-t" => some .terminal | "-u" => some .setUserId
  | "-w" => some .writable | "-x" => some .executable | "-G" => some .ownedGroup
  | "-N" => some .modified | "-O" => some .ownedUser | "-S" => some .socket
  | "-o" => some .option | "-v" => some .variableSet | "-R" => some .nameRef
  | "-z" => some .emptyString | "-n" => some .nonemptyString
  | _ => none

def binary? : String → Option BinaryTest
  | "-ef" => some .sameFile | "-nt" => some .newer | "-ot" => some .older
  | "=" => some .matchSingle | "==" => some .matchDouble | "!=" => some .noMatch
  | "=~" => some .regex | "<" => some .before | ">" => some .after
  | "-eq" => some .eq | "-ne" => some .ne | "-lt" => some .lt
  | "-le" => some .le | "-gt" => some .gt | "-ge" => some .ge
  | _ => none

abbrev TestExpr := Conditional Word

private def connect (read : ReadParts) (term : P TestExpr) (k : String) (op : LogicOp) :
    P TestExpr := do
  let mut lhs ← term
  for _ in [:(← remaining)] do
    linebreak read
    if !(← accept k) then break
    linebreak read
    lhs := .connect op lhs (← term)
  return lhs

def condition (read : ReadParts) : Nat → P TestExpr
  | 0 => depthError
  | n + 1 => do
    let term : P TestExpr := do
      let mut neg := 0
      for _ in [:(← remaining)] do
        if !(← accept "!") then break
        neg := neg + 1
        linebreak read
      let mut expr ← (do
        if ← accept "(" then
          linebreak read
          let inner ← condition read n
          requireToken ")"
          return Conditional.group inner
        let k ← token
        if let some op := unary? k then
          requireToken k
          spaces
          return .unary op (← word read .conditional)
        let lhs ← word read .conditional
        spaces
        let opName ← token
        if let some op := binary? opName then
          requireToken opName
          spaces
          let mode := if op == .regex then Mode.regex else .testPattern
          return .binary op lhs (← word read mode)
        return .word lhs)
      for _ in [:neg] do expr := .negate expr
      return expr
    connect read (connect read term "&&" .andThen) "||" .orElse

private def block (parse : ReadList) (stop : String) : P CommandList := do
  let body ← parse [stop] false
  requireToken stop
  return body

private def ifThen (parse : ReadList) : P Compound := do
  let mut branches := #[]
  for _ in [:(← remaining) + 1] do
    let test ← block parse "then"
    let body ← parse ["elif", "else", "fi"] false
    branches := branches.push (BranchF.mk test body)
    if !(← accept "elif") then break
  let other ← if ← accept "else" then some <$> block parse "fi"
    else do requireToken "fi"; pure none
  let b :: bs := branches.toList | syntaxError "missing if branch"
  return .ifThen ⟨b, bs⟩ other

private def arithmeticField (read : ReadParts) (stop : String) : P (Option Word) := do
  let w ← word read .arithmetic stop true
  expect stop
  return if w.parts.isEmpty then none else some w

private def iteration (parse : ReadList) (read : ReadParts) (kind : IterationKind) :
    P Compound := do
  spaces
  let mut make : CommandList → Compound := CompoundF.braceGroup
  if (← get).starts "((" && kind == .forEach then
    advance 2
    let init ← arithmeticField read ";"
    let test ← arithmeticField read ";"
    let step ← arithmeticField read ")"
    expect ")"
    make := CompoundF.arithmeticFor init test step
    spaces
    discard <| accept ";"
  else
    -- Bash checks whether the variable is assignable when the loop runs.
    let start ← position
    let spelling ← token
    discard <| word read
    let name ← if spelling == "<word>" then bytesFrom start else pure spelling.toUTF8
    linebreak read
    let mut src := IterationSource.positional
    if ← accept "in" then
      let mut words := #[]
      for _ in [:(← remaining)] do
        spaces
        if (← get).operator.isSome || (← get).done then break
        words := words.push (← word read)
      src := .explicitWords words.toList
    discard <| accept ";"
    make := CompoundF.iterate kind name src
  linebreak read
  if ← accept "{" then return make (← block parse "}")
  requireToken "do"
  return make (← block parse "done")

private def caseOf (parse : ReadList) (read : ReadParts) : P Compound := do
  spaces
  let subject ← word read
  linebreak read
  requireToken "in"
  let mut arms := #[]
  let mut last := none
  for _ in [:(← remaining)] do
    linebreak read
    if (← token) == "esac" then break
    let parens ← accept "("
    spaces
    let first ← word read
    let mut rest := #[]
    for _ in [:(← remaining)] do
      spaces
      if !(← accept "|") then break
      spaces
      rest := rest.push (← word read)
    requireToken ")"
    let body ← parse [";;", ";&", ";;&", "esac"] false
    let arm := CaseArmF.mk parens ⟨first, rest.toList⟩ body
    if ← accept ";;" then arms := arms.push (arm, CaseEnd.stop)
    else if ← accept ";&" then arms := arms.push (arm, .fallThrough)
    else if ← accept ";;&" then arms := arms.push (arm, .retest)
    else
      last := some arm
      break
  requireToken "esac"
  return .caseOf subject ⟨arms.toList, last⟩

def compound? (parse : ReadList) (read : ReadParts) : P (Option Compound) := do
  if let some expr ← doubleParen? read then return some (.arithmetic expr)
  if ← accept "(" then
    let body ← block parse ")"
    if body.terminated.isEmpty && body.final.isNone then syntaxError "empty subshell"
    return some (.subshell body)
  if ← accept "{" then return some (.braceGroup (← block parse "}"))
  if ← accept "[[" then
    linebreak read
    let expr ← condition read (← get).ctx.maxDepth
    requireToken "]]"
    return some (.conditional expr)
  if ← accept "if" then return some (← ifThen parse)
  if ← accept "for" then return some (← iteration parse read .forEach)
  if ← accept "select" then return some (← iteration parse read .select)
  if ← accept "case" then return some (← caseOf parse read)
  let k ← token
  if k == "while" || k == "until" then
    requireToken k
    let test ← block parse "do"
    let body ← block parse "done"
    return some (.loop (if k == "while" then .whileTrue else .untilTrue) test body)
  return none

private def trailing (read : ReadParts) : P (List Redirection) := do
  let mut rs := #[]
  for _ in [:(← remaining)] do
    let s ← get
    spaces
    let some r ← redirect? read | set s; break
    rs := rs.push r
  return rs.toList

private def functionBody (parse : ReadList) (read : ReadParts) (keyword : Bool)
    (name : ByteArray) : P Command := do
  spaces
  let parens ← accept "("
  if parens then
    spaces
    requireToken ")"
  let style := if keyword then
      (if parens then FunctionStyle.keywordParens else .keyword)
    else .nameParens
  linebreak read
  let i ← position
  let some form ← compound? parse read | syntaxError "expected function body"
  let span ← spanFrom i
  return .function style name ⟨span, form⟩ (← trailing read)

def command (parse : ReadList) (read : ReadParts) : P (Located Command) := do
  spaces
  expandAlias true
  let start ← position
  let coproc ← accept "coproc"
  let mut name := none
  if coproc then
    spaces
    let s ← get
    if nameStart s.char then
      let candidate ← takeJoinedWhile nameChar
      spaces
      if ["{", "(", "if", "for", "while", "until", "case", "[["].contains (← token) then
        name := some candidate
      else set s
  let bodyStart ← position
  let cmd ← (do
    if let some form ← compound? parse read then
      return Command.compound form (← trailing read)
    if ["then", "elif", "else", "fi", "do", "done", "esac", "}"].contains (← token) then
      syntaxError "unexpected reserved word"
    if ← accept "function" then
      spaces
      let i ← position
      discard <| word read
      return ← functionBody parse read true (← bytesFrom i)
    let cmd ← simple read
    if let .simple ⟨.word w, []⟩ := cmd then
      let s ← get
      spaces
      if (← token) == "(" then
        let some fn := w.span.read? s.src | syntaxError "invalid function name span"
        return ← functionBody parse read false fn
      set s
    return cmd)
  let result ← if coproc then pure (Command.coproc name ⟨← spanFrom bodyStart, cmd⟩)
    else pure cmd
  return ⟨← spanFrom start, result⟩

end BashLean.Parser
