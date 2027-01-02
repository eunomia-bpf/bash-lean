import Init

/-!
# POSIX and Bash shell syntax

Spans use byte offsets in the original input. The tree records grammatical
choices before expansion. In particular a word is never an argument vector
and a redirection operand can still require expansion.

Types ending in F take the type of nested commands as a parameter. Closing
the recursion at Command lets substitutions contain the very same grammar
as the outer script. Concrete names such as Word are defined below it.
-/

namespace BashLean.Syntax

/-- Half-open range starting at `start`, including zero-length insertions. -/
structure Span where
  start : Nat
  length : Nat
  deriving Repr, DecidableEq

def Span.stop (s : Span) := s.start + s.length

/-- Reject out-of-bounds ranges instead of silently truncating them. -/
def Span.read? (s : Span) (src : ByteArray) : Option ByteArray :=
  if s.stop ≤ src.size then some (src.extract s.start s.stop) else none

structure Located (α : Type) where
  span : Span
  value : α

/-- A nonempty sequence, also used for alternatives in patterns. -/
structure OneOrMore (α : Type) where
  first : α
  rest : List α

def OneOrMore.toList {α : Type} (xs : OneOrMore α) := xs.first :: xs.rest

/-! ## Commands connected by shell operators -/

inductive PipeOp where
  | stdout | stdoutAndStderr  -- | and |&
  deriving Repr, DecidableEq

inductive PipelinePrefix where
  | negate
  | time (posixFormat endOptions : Bool)
  deriving Repr, DecidableEq

/-- Bash also accepts a standalone `time` or `!` at a list terminator. -/
inductive PipelineF (cmd : Type) where
  | commands (prefixes : List PipelinePrefix) (first : Located cmd)
      (rest : List (PipeOp × Located cmd))
  | prefixOnly (prefixes : OneOrMore PipelinePrefix)

inductive LogicOp where
  | andThen | orElse
  deriving Repr, DecidableEq

/-- Equal precedence, left to right. Every connector has a right operand. -/
structure AndOrF (cmd : Type) where
  first : PipelineF cmd
  rest : List (LogicOp × PipelineF cmd)

inductive Separator where
  | semicolon | newline | background
  deriving Repr, DecidableEq

/-- Only the last chain may lack a separator. Empty input is representable. -/
structure CommandListF (cmd : Type) where
  terminated : List (AndOrF cmd × Separator)
  final : Option (AndOrF cmd)

/-! ## Word syntax -/

inductive SpecialParam where
  | at | star | status | count | flags | pid | lastAsync | shellName | lastArg
  deriving Repr, DecidableEq

inductive AllElements where
  | at | star
  deriving Repr, DecidableEq

inductive Subscript (w : Type) where
  | all (mode : AllElements)
  | index (expr : w)

inductive Parameter (w : Type) where
  | variable (name : ByteArray) (subscript : Option (Subscript w))
  | positional (index : Nat)
  | special (param : SpecialParam)

inductive DefaultOp where
  | useDefault | assignDefault | errorIfUnset | useAlternate
  deriving Repr, DecidableEq

inductive Side where
  | start | finish
  deriving Repr, DecidableEq

inductive ReplaceMode where
  | first | all | anchored (side : Side)
  deriving Repr, DecidableEq

inductive Transform where
  | upper | upperFirst | lower | escaped | quoted | promptString
  | assignment | attributes | quotedPairs | splitPairs
  deriving Repr, DecidableEq

/-- Operands stay nested and unevaluated, including the lazy default word. -/
inductive ParamOp (w : Type) where
  | value
  | length
  | defaulting (op : DefaultOp) (testNull : Bool) (operand : w)
  | substring (offset : w) (length : Option w)
  | remove (side : Side) (longest : Bool) (pattern : w)
  | replace (mode : ReplaceMode) (pattern : w) (replacement : Option w)
  | changeCase (upper all : Bool) (pattern : Option w)
  | toggleCase (all : Bool) (pattern : Option w)
  | transform (op : Transform)

/-- Bash can read a balanced substitution that would fail if expanded. -/
inductive SubstitutionError where
  | name | operator | lengthSuffix | transformation | emptySubscript
  deriving Repr, DecidableEq

inductive Expansion (w : Type) where
  | badSubstitution (reason : SubstitutionError) (spelling : Span)
  | bare (param : Parameter w)
  | braced (indirect : Bool) (param : Parameter w) (op : ParamOp w)
  | names (stem : ByteArray) (mode : AllElements)     -- ${!name*}
  | indices (name : ByteArray) (mode : AllElements)  -- ${!name[@]}

inductive Direction where
  | input | output
  deriving Repr, DecidableEq

inductive GlobOp where
  | optional | zeroOrMore | oneOrMore | exactlyOne | except
  deriving Repr, DecidableEq

inductive SubstitutionStyle where
  | dollarParen | backquote
  deriving Repr, DecidableEq

inductive ArithmeticStyle where
  | doubleParen | brackets
  deriving Repr, DecidableEq

/--
Literal payloads and ANSI-C escape spellings are bytes. A quoted empty list
is significant. Arithmetic input still contains shell expansions, so its
operator grammar must be interpreted after those expansions.
-/
inductive WordPartF (cmd : Type) where
  | literal (bytes : ByteArray)
  | escaped (byte : UInt8)
  | continuation
  | singleQuoted (bytes : ByteArray)
  | ansiCQuoted (spelling : ByteArray)
  | doubleQuoted (parts : List (WordPartF cmd))
  | localized (parts : List (WordPartF cmd))
  | parameter (expansion : Expansion (List (WordPartF cmd)))
  | arithmetic (style : ArithmeticStyle) (parts : List (WordPartF cmd))
  | command (style : SubstitutionStyle) (body : CommandListF cmd)
  | process (direction : Direction) (body : CommandListF cmd)
  | tilde (stem : ByteArray)
  | alternatives (first second : List (WordPartF cmd)) (rest : List (List (WordPartF cmd)))
  | sequence (start stop : ByteArray) (step : Option ByteArray)
  | star
  | question
  | bracket (parts : List (WordPartF cmd))
  | extglob (op : GlobOp) (patterns : OneOrMore (List (WordPartF cmd)))
  /-- A substitution pattern ended before this group closed. Keep
  the operator and its arms distinct from a literal byte sequence. -/
  | unclosedExtglob (op : GlobOp) (patterns : OneOrMore (List (WordPartF cmd)))

structure WordF (cmd : Type) where
  span : Span
  parts : List (WordPartF cmd)

/-- Whether a word part is a brace sequence such as `{1..3}`. -/
def WordPartF.isSequence {cmd : Type} : WordPartF cmd → Bool
  | .sequence _ _ _ => true
  | _ => false

/-- Whether a word part is a brace alternative set such as `{a,b}`. -/
def WordPartF.isAlternatives {cmd : Type} : WordPartF cmd → Bool
  | .alternatives _ _ _ => true
  | _ => false

/-! ## Assignments and redirections -/

inductive AssignOp where
  | set | append
  deriving Repr, DecidableEq

inductive ArrayElement (w : Type) where
  | plain (value : w)
  | keyed (key : w) (op : AssignOp) (value : w)

inductive AssignValue (w : Type) where
  | scalar (value : w)
  | array (elements : List (ArrayElement w))

structure Assignment (w : Type) where
  name : ByteArray
  subscript : Option (Subscript w)
  op : AssignOp
  value : AssignValue w

/-- A missing descriptor, a numeric prefix, or Bash's {varname} syntax. -/
inductive FdSource where
  | implicitFd | number (fd : Nat) | variable (name : ByteArray)
  deriving DecidableEq

inductive FileOp where
  | read | write | append | clobber | readWrite
  deriving Repr, DecidableEq

/-- The last form can expand to a descriptor, a move, a close, or a filename. -/
inductive DupTarget (w : Type) where
  | copy (fd : Nat)
  | move (fd : Nat)
  | close
  | word (operand : w)

inductive HereBody (cmd : Type) where
  | literal (bytes : ByteArray)
  | expandable (parts : List (WordPartF cmd))

/--
The delimiter word retains its spelling. The delimiter bytes are the result
of quote removal. Quoting selects a literal body. Body and terminator have
separate ranges since several documents can follow a single command line.
-/
structure HereDocF (cmd : Type) where
  stripTabs : Bool
  delimiterWord : WordF cmd
  delimiter : ByteArray
  bodySpan : Span
  body : HereBody cmd
  terminator : Option Span  -- missing at end of input

inductive RedirOpF (cmd : Type) where
  | file (op : FileOp) (path : WordF cmd)
  | dup (direction : Direction) (target : DupTarget (WordF cmd))
  | both (append : Bool) (path : WordF cmd) -- &> and &>>
  | hereDoc (doc : HereDocF cmd)
  | hereString (word : WordF cmd)

structure RedirectionF (cmd : Type) where
  span : Span
  source : FdSource
  op : RedirOpF cmd

/-- Interleaving matters, even in a command with no command name. -/
inductive SimplePartF (cmd : Type) where
  | word (arg : WordF cmd)
  | assignment (binding : Located (Assignment (WordF cmd)))
  | redirection (redir : RedirectionF cmd)

/-! ## Compound syntax -/

inductive LoopKind where
  | whileTrue | untilTrue
  deriving Repr, DecidableEq

inductive IterationKind where
  | forEach | select
  deriving Repr, DecidableEq

/-- An omitted `in` iterates over positional parameters. Explicit `in` can be empty. -/
inductive IterationSource (w : Type) where
  | positional
  | explicitWords (words : List w)

inductive CaseEnd where
  | stop | fallThrough | retest -- ;;, ;&, ;;&
  deriving Repr, DecidableEq

structure CaseArmF (cmd : Type) where
  parenthesized : Bool
  patterns : OneOrMore (WordF cmd)
  body : CommandListF cmd

/-- Only the last arm may omit its terminator. -/
structure CaseArmsF (cmd : Type) where
  terminated : List (CaseArmF cmd × CaseEnd)
  final : Option (CaseArmF cmd)

inductive UnaryTest where
  | existsA | existsE | blockDevice | charDevice | directory | regular
  | setGroupId | symlinkH | symlinkL | sticky | fifo | readable | nonemptyFile
  | terminal | setUserId | writable | executable | ownedGroup | modified
  | ownedUser | socket | option | variableSet | nameRef | emptyString | nonemptyString
  deriving Repr, DecidableEq

inductive BinaryTest where
  | sameFile | newer | older
  | matchSingle | matchDouble | noMatch | regex | before | after
  | eq | ne | lt | le | gt | ge
  deriving Repr, DecidableEq

/-- Inside [[ ... ]] the right operand can be a pattern or a regular expression.
Its quote boundaries must survive parsing. -/
inductive Conditional (w : Type) where
  | word (arg : w)
  | unary (op : UnaryTest) (arg : w)
  | binary (op : BinaryTest) (lhs rhs : w)
  | negate (arg : Conditional w)
  | group (arg : Conditional w)
  | connect (op : LogicOp) (lhs rhs : Conditional w)

structure BranchF (cmd : Type) where
  condition : CommandListF cmd
  body : CommandListF cmd

inductive FunctionStyle where
  | nameParens | keyword | keywordParens
  deriving Repr, DecidableEq

inductive CompoundF (cmd : Type) where
  | subshell (body : CommandListF cmd)
  | braceGroup (body : CommandListF cmd)
  | ifThen (branches : OneOrMore (BranchF cmd)) (otherwise : Option (CommandListF cmd))
  | loop (kind : LoopKind) (condition body : CommandListF cmd)
  | iterate (kind : IterationKind) (name : ByteArray)
      (source : IterationSource (WordF cmd)) (body : CommandListF cmd)
  | arithmeticFor (init test step : Option (WordF cmd)) (body : CommandListF cmd)
  | caseOf (subject : WordF cmd) (arms : CaseArmsF cmd)
  | arithmetic (expr : WordF cmd)
  | conditional (expr : Conditional (WordF cmd))

/-- Function redirections belong to the body and apply at invocation. -/
inductive Command where
  | simple (parts : OneOrMore (SimplePartF Command))
  | compound (form : CompoundF Command) (redirs : List (RedirectionF Command))
  | function (style : FunctionStyle) (name : ByteArray) (body : Located (CompoundF Command))
      (redirs : List (RedirectionF Command))
  | coproc (name : Option ByteArray) (body : Located Command)

abbrev WordPart := WordPartF Command
abbrev Word := WordF Command
abbrev HereDoc := HereDocF Command
abbrev RedirOp := RedirOpF Command
abbrev Redirection := RedirectionF Command
abbrev SimplePart := SimplePartF Command
abbrev Compound := CompoundF Command
abbrev Pipeline := PipelineF Command
abbrev AndOr := AndOrF Command
abbrev CommandList := CommandListF Command

/-- Original bytes include trivia, line endings and all deferred heredoc bodies.
Each span in the tree is relative to this buffer, including nested commands. -/
structure Script where
  source : ByteArray
  body : CommandList

end BashLean.Syntax
