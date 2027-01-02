import BashLean.Parser.Parser

/-!
# Case-conversion maps and single-character patterns

The pure core of `${NAME^pat}` / `${NAME^^pat}` / `${NAME,pat}` /
`${NAME,,pat}` / `${NAME~pat}` / `${NAME~~pat}`: bytewise case maps
over ASCII and Latin-1 letters, and a compiled single-character
glob pattern. The operand compilation and environment lookup live in
`BashLean.Semantics.StaticWord`, which expands unquoted expansions
first and reads their bytes as glob syntax again, as Bash does.

Conversion is bytewise over the value's UTF-8 bytes. How Bash converts
a letter outside ASCII depends on the locale, which `Env` does not
determine, so `caseSupported` admits only ASCII values. It also admits
only patterns whose single-character match is certain.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser

/-- Uppercase one ASCII byte: a lowercase letter maps to its
uppercase. Every other byte has no uppercase form. -/
def upperByte (b : UInt8) : Option UInt8 :=
  if 97 ≤ b.toNat && b.toNat ≤ 122 then some (b - 32) else none

/-- Lowercase one ASCII byte: an uppercase letter maps to its
lowercase. Every other byte has no lowercase form. -/
def lowerByte (b : UInt8) : Option UInt8 :=
  if 65 ≤ b.toNat && b.toNat ≤ 90 then some (b + 32) else none

/-- Uppercase one ASCII byte, or the byte itself when it is not a
lowercase letter. -/
def upperOr (b : UInt8) : UInt8 := (upperByte b).getD b

/-- Lowercase one ASCII byte, or the byte itself when it is not an
uppercase letter. -/
def lowerOr (b : UInt8) : UInt8 := (lowerByte b).getD b

/-- Toggle one ASCII byte's case, or the byte itself when it is not
a letter. -/
def toggleByte (b : UInt8) : UInt8 := ((upperByte b).or (lowerByte b)).getD b

/-- The leading byte of a Latin-1 letter's UTF-8 form: `194` or `195`. -/
def latin1Lead (b : UInt8) : Bool := b == 194 || b == 195

/-- Whether a byte is the second half of a Latin-1 lower-case letter
that uppercases within Latin-1: `160..190`, excluding `183` (÷).
`191` is `ÿ`, whose uppercase `Ÿ` is a three-byte form outside the
fragment. -/
def latin1Lower? (b : UInt8) : Bool :=
  160 ≤ b.toNat && b.toNat ≤ 190 && b.toNat != 183

/-- Whether a byte is the second half of a Latin-1 upper-case letter:
`128..158`, excluding `151` (×). `159` is ß, which Bash leaves
unchanged in this locale. -/
def latin1Upper? (b : UInt8) : Bool :=
  128 ≤ b.toNat && b.toNat ≤ 158 && b.toNat != 151

/-- Whether a byte is the second half of a Latin-1 letter that case
conversion can change. -/
def latin1Letter? (b : UInt8) : Bool := latin1Lower? b || latin1Upper? b

/-- Uppercase a Latin-1 pair: `[195, b]` becomes `[195, b - 32]` when
`b` is a lower-case letter byte; anything else is unchanged. The
`ÿ` special case (U+0178, a three-byte form) is outside the fragment. -/
def upperPair (lead : UInt8) (b : UInt8) : List UInt8 :=
  if lead == 195 && latin1Lower? b then [195, b - 32] else [lead, b]

/-- Lowercase a Latin-1 pair: `[195, b]` becomes `[195, b + 32]` when
`b` is an upper-case letter byte; anything else is unchanged. -/
def lowerPair (lead : UInt8) (b : UInt8) : List UInt8 :=
  if lead == 195 && latin1Upper? b then [195, b + 32] else [lead, b]

/-- Toggle a Latin-1 pair between its upper and lower forms. -/
def togglePair (lead : UInt8) (b : UInt8) : List UInt8 :=
  if lead == 195 && latin1Lower? b then [195, b - 32]
  else if lead == 195 && latin1Upper? b then [195, b + 32]
  else [lead, b]

/-- Uppercase a byte run, consuming the next byte as the second half
of a Latin-1 letter when the byte opens one. -/
def upperChar : List UInt8 → List UInt8
  | [] => []
  | [b] => [upperOr b]
  | b :: b' :: rest =>
    if latin1Lead b && latin1Letter? b' then upperPair b b' ++ upperChar rest
    else upperOr b :: upperChar (b' :: rest)

/-- Lowercase a byte run, consuming the next byte as the second half
of a Latin-1 letter when the byte opens one. -/
def lowerChar : List UInt8 → List UInt8
  | [] => []
  | [b] => [lowerOr b]
  | b :: b' :: rest =>
    if latin1Lead b && latin1Letter? b' then lowerPair b b' ++ lowerChar rest
    else lowerOr b :: lowerChar (b' :: rest)

/-- Toggle a byte run, consuming the next byte as the second half
of a Latin-1 letter when the byte opens one. -/
def toggleChar : List UInt8 → List UInt8
  | [] => []
  | [b] => [toggleByte b]
  | b :: b' :: rest =>
    if latin1Lead b && latin1Letter? b' then togglePair b b' ++ toggleChar rest
    else toggleByte b :: toggleChar (b' :: rest)

/-- Whether a byte belongs to a POSIX class in the `C` locale. -/
def posixClassContains (name : List UInt8) (b : UInt8) : Bool :=
  match name with
  | [97, 108, 112, 104, 97, 58] => (65 ≤ b.toNat && b.toNat ≤ 90) || (97 ≤ b.toNat && b.toNat ≤ 122)
  | [100, 105, 103, 105, 116, 58] => 48 ≤ b.toNat && b.toNat ≤ 57
  | [97, 108, 110, 117, 109, 58] => (48 ≤ b.toNat && b.toNat ≤ 57) ||
      (65 ≤ b.toNat && b.toNat ≤ 90) || (97 ≤ b.toNat && b.toNat ≤ 122)
  | [115, 112, 97, 99, 101, 58] => b == 9 || b == 10 || b == 11 || b == 12 || b == 13 || b == 32
  | [117, 112, 112, 101, 114, 58] => 65 ≤ b.toNat && b.toNat ≤ 90
  | [108, 111, 119, 101, 114, 58] => 97 ≤ b.toNat && b.toNat ≤ 122
  | [112, 117, 110, 99, 116, 58] => (33 ≤ b.toNat && b.toNat ≤ 47) ||
      (58 ≤ b.toNat && b.toNat ≤ 64) || (91 ≤ b.toNat && b.toNat ≤ 96) ||
      (123 ≤ b.toNat && b.toNat ≤ 126)
  | [120, 100, 105, 103, 105, 116, 58] => (48 ≤ b.toNat && b.toNat ≤ 57) ||
      (65 ≤ b.toNat && b.toNat ≤ 70) || (97 ≤ b.toNat && b.toNat ≤ 102)
  | [99, 110, 116, 114, 108, 58] => b.toNat ≤ 31 || b == 127
  | [103, 114, 97, 112, 104, 58] => 33 ≤ b.toNat && b.toNat ≤ 126
  | [112, 114, 105, 110, 116, 58] => 32 ≤ b.toNat && b.toNat ≤ 126
  | [98, 108, 97, 110, 107, 58] => b == 9 || b == 32
  | _ => false

/-- One member of a bracket class: a single byte, a byte range, a
POSIX character class, or a collating element (`[[.h.]]`), which
matches its single byte. A range whose endpoints are not both
single bytes never forms, so such a bracket matches nothing. -/
inductive BracketItem where
  | single (b : UInt8)
  | range (lo hi : UInt8)
  | posix (name : List UInt8)
  | collating (b : UInt8)
  | invalid
  deriving Repr, DecidableEq

/-- Whether a bracket item matches a byte. A reversed range matches
nothing. -/
def bracketItemMatches : BracketItem → UInt8 → Bool
  | .single b, c => b == c
  | .range lo hi, c => lo ≤ c && c ≤ hi
  | .posix name, c => posixClassContains name c
  | .collating b, c => b == c
  | .invalid, _ => false

/-- A compiled single-character glob token: a literal byte, the
single-character wildcard, the whole-word wildcard, or a bracket
class. The bracket class keeps its items, with the `^`/`!`
negation flag already peeled off. -/
inductive GlobTok where
  | lit (b : UInt8)
  | any
  | all
  | bracket (negated : Bool) (items : List BracketItem)
  deriving Repr, DecidableEq

/-- Whether a byte is a member of a bracket class, ignoring negation. -/
def bracketContains (items : List BracketItem) (b : UInt8) : Bool :=
  items.any (fun item => bracketItemMatches item b)

/-- Whether a bracket class matches a byte: membership, flipped by
negation. -/
def bracketMatch (negated : Bool) (items : List BracketItem) (b : UInt8) : Bool :=
  if items.contains BracketItem.invalid then false
  else
    let m := bracketContains items b
    if negated then !m else m

/-- Whether a compiled pattern matches a single value byte. A `star`
token matches any byte, including a literal `*`. -/
def tokMatches : GlobTok → UInt8 → Bool
  | .lit b, c => b == c
  | .any, _ => true
  | .all, _ => true
  | .bracket negated items, c => bracketMatch negated items c

/-- Whether a compiled pattern matches one whole character as a
single-character glob: `*` tokens consume no character of their
own, and at most one non-star token consumes the character. A
pattern with no non-star token matches every character; a pattern
with two or more matches none. -/
def singleCharMatch : List GlobTok → UInt8 → Bool
  | [], _ => false
  | .all :: rest, c => singleCharMatch rest c
  | t :: rest, c => tokMatches t c && rest.all (· == .all)

/-- Whether a compiled pattern matches the head byte of a value as a
single-character glob: the pattern must be `*` tokens around at
most one non-star token. -/
def patternMatchesHead : List GlobTok → List UInt8 → Bool
  | [], _ => false
  | _ :: _, [] => false
  | toks, c :: _ => toks.all (· == .all) || singleCharMatch toks c

/-- Whether a pattern has at most one non-star token, so its
single-character glob match is decided by that token alone. -/
def patternSingleChar (toks : List GlobTok) : Bool :=
  toks.countP (fun t => t != .all) ≤ 1

/-- A member of a bracket class as parsed from its parts: a single
byte, a POSIX class name, or a collating element. -/
inductive BracketMember where
  | byte (b : UInt8)
  | class (name : List UInt8)
  | collating (b : UInt8)
  deriving Repr, DecidableEq

/-- Flatten unquoted literals and continuations to bytes. -/
def bracketBytes : List WordPart → Option (List UInt8)
  | [] => some []
  | .literal b :: ps =>
    (bracketBytes ps).map fun rest =>
      -- A literal starting with `[` is the content of a nested
      -- bracket: a POSIX class (`[:alpha:`) ends in `:` and a
      -- collating element (`[.a.`) ends in `.`; both are closed
      -- with `]` here, unless the literal already ends with one.
      if b.toList.head? == some 91 && (b.toList.getLast? == some 58 || b.toList.getLast? == some 46) &&
          b.toList.getLast? != some 93 then
        b.toList ++ [93] ++ rest
      else b.toList ++ rest
  | .continuation :: ps => bracketBytes ps
  | .bracket inner :: ps =>
    (bracketBytes inner).bind fun innerBytes =>
      (bracketBytes ps).map fun rest =>
        let wrapped := if innerBytes.head? == some 91 then innerBytes else [91] ++ innerBytes
        -- A nested bracket whose own bytes already end with `]`
        -- (e.g. `[:alpha:]` flattened from a `.bracket` part) is
        -- closed; do not append a second `]` before the next part.
        if wrapped.getLast? == some 93 then wrapped ++ rest else wrapped ++ [93] ++ rest
  | _ :: _ => none

/-- Read a nested `.bracket` part as a POSIX class or collating
element: `[:name:]` (leading `:`, then a name ending in `:`) or
`[[.c.]]` (leading `.`, then one byte, then `.`). -/
def bracketClassOf : List WordPart → Option BracketMember
  | .literal first :: ps =>
    if first.toList.head? == some 91 then
      match (if first.toList.length = 1 then [] else
        [.literal (first.toList.drop 1).toByteArray]) ++ ps with
      | .literal second :: rest =>
        if second.toList.head? == some 58 then
          (bracketBytes ((if second.toList.length = 1 then [] else
            [.literal (second.toList.drop 1).toByteArray]) ++ rest)).bind fun bytes =>
            if bytes.getLast? == some 58 then some (.class bytes) else none
        else if second.toList.head? == some 46 then
          match second.toList with
          | _ :: [c, 46] => some (.collating c)
          | _ :: restBytes =>
            match bracketBytes ((if restBytes.isEmpty then [] else [.literal restBytes.toByteArray]) ++ rest) with
            | some ([c, 46]) => some (.collating c)
            | _ => none
          | [] => none
        else none
      | _ => none
    else if first.toList.head? == some 58 then
      (bracketBytes ((if first.toList.length = 1 then [] else
        [.literal (first.toList.drop 1).toByteArray]) ++ ps)).bind fun bytes =>
        if bytes.getLast? == some 58 then some (.class bytes) else none
    else if first.toList.head? == some 46 then
      match first.toList with
      | _ :: [c, 46] => some (.collating c)
      | _ :: restBytes =>
        match bracketBytes ((if restBytes.isEmpty then [] else [.literal restBytes.toByteArray]) ++ ps) with
        | some ([c, 46]) => some (.collating c)
        | _ => none
      | [] => none
    else none
  | _ => none

/-- Flatten a bracket class's parts into member bytes, keeping a
nested `.bracket` part as its own member. Only unquoted literals
and continuations supply bytes; anything else rejects the class. -/
def bracketMembers : List WordPart → Option (List BracketMember)
  | [] => some []
  | .literal b :: ps => (bracketMembers ps).map (fun rest => b.toList.map BracketMember.byte ++ rest)
  | .continuation :: ps => bracketMembers ps
  | .bracket inner :: ps =>
    match bracketClassOf inner with
    | none => none
    | some member => (bracketMembers ps).map (member :: ·)
  | .star :: ps => (bracketMembers ps).map (BracketMember.byte 42 :: ·)
  | .question :: ps => (bracketMembers ps).map (BracketMember.byte 63 :: ·)
  | _ :: _ => none

/-- Convert a class's member list to items. A `-` between two
single bytes forms a range; a `-` at the end, or next to a class
or collating element, is a literal member. A range with a class
or collating element as an endpoint never forms, so the whole
class matches nothing there. -/
def bracketItemsOf : List BracketMember → Option (List BracketItem)
  | [] => some []
  | [.byte lo, .byte 45, .byte hi] => some [.range lo hi]
  | .byte lo :: .byte 45 :: member :: rest =>
    match member with
    | .byte hi => (bracketItemsOf rest).map (.range lo hi :: ·)
    | .class _ | .collating _ => (bracketItemsOf rest).map (.invalid :: ·)
  | .byte b :: rest => (bracketItemsOf rest).map (.single b :: ·)
  | .class name :: rest => (bracketItemsOf rest).map (.posix name :: ·)
  | .collating b :: rest => (bracketItemsOf rest).map (.collating b :: ·)

/-- Is the match of this token certain? A `[` or `\` inside a bracket
class may start a class such as `[:alpha:]` or quote the next
member; a non-ASCII member would depend on the locale. -/
def tokSupported : GlobTok → Bool
  | .lit b => b < 128
  | .any | .all => true
  | .bracket _ items => items.all fun item => match item with
      | .single b => b < 128
      | .range lo hi => lo < 128 && hi < 128
      | .collating b => b < 128
      | .posix name => name.all (· < 128)
      | .invalid => true

/-- Does the model convert this value with this pattern as Bash does? The value
must be ASCII. Bash matches the pattern against one whole character,
so a pattern with two or more non-star tokens matches nothing
certainly, and a pattern with at most one is decided by that token. -/
def caseSupported (pat : Option (List GlobTok)) (v : List UInt8) : Bool :=
  v.all (· < 128) && match pat with
    | none => true
    | some toks => !toks.isEmpty && toks.all tokSupported

/-- Scan a POSIX class name after `[:`, up to and including the
closing `:`. Returns the name bytes and the rest after the colon. -/
def posixName : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: bs =>
    if b == 58 then
      match bs with
      | 93 :: rest => some ([b], rest)
      | _ => none
    else match posixName bs with
      | none => none
      | some (name, rest) => some (b :: name, rest)

/-- Scan a collating element after `[[.`: exactly one byte, then
`.` and `]`. Returns the byte and the rest after the element. -/
def collateChar : List UInt8 → Option (UInt8 × List UInt8)
  | b :: 46 :: 93 :: rest => some (b, rest)
  | _ => none

/-- Parse bracket items until the closing `]`, accumulating items in
reverse, with fuel. A `-` between two single bytes forms a range; a
`-` at the end, or next to a class or collating element, is a literal
member. A range with a class or collating element as an endpoint
never forms, so the whole class matches nothing there. -/
def bracketItemsFuel : Nat → Bool → List BracketItem → List UInt8 → Option (GlobTok × List UInt8)
  | 0, _, _, _ => none
  | _ + 1, negated, acc, [] => if acc.isEmpty then none else some (.bracket negated acc.reverse, [])
  | fuel + 1, negated, acc, b :: bs =>
    if b == 93 && !acc.isEmpty then some (.bracket negated acc.reverse, bs)
    else if b == 93 then
      match bs with
      | c :: rest =>
        if c == 45 then
          match rest with
          | hi :: rest' => bracketItemsFuel fuel negated (BracketItem.range b hi :: acc) rest'
          | [] => bracketItemsFuel fuel negated (BracketItem.single b :: BracketItem.single 45 :: acc) bs
        else bracketItemsFuel fuel negated (BracketItem.single b :: acc) bs
      | [] => none
    else if b == 91 && bs.head? == some 58 then
      match posixName (List.drop 1 bs) with
      | none => none
      | some (name, rest) => bracketItemsFuel fuel negated (BracketItem.posix name :: acc) rest
    else if b == 91 && bs.head? == some 46 then
      match collateChar (List.drop 1 bs) with
      | none => none
      | some (c, rest) => bracketItemsFuel fuel negated (BracketItem.collating c :: acc) rest
    else match bs with
      | c :: rest =>
        if c == 45 then
          match rest with
          | 91 :: (58 :: _) =>
            match posixName (List.drop 2 rest) with
            | none => none
            | some (_name, rest') =>
              if acc.isEmpty then
                bracketItemsFuel fuel negated (BracketItem.invalid :: acc) rest'
              else
                bracketItemsFuel fuel negated (BracketItem.single b :: BracketItem.single 45 :: acc) (91 :: rest)
          | 91 :: (46 :: _) =>
            match collateChar (List.drop 2 rest) with
            | none => none
            | some (_c2, rest') =>
              if acc.isEmpty then
                bracketItemsFuel fuel negated (BracketItem.invalid :: acc) rest'
              else
                bracketItemsFuel fuel negated (BracketItem.single b :: BracketItem.single 45 :: acc) (91 :: rest)
          | hi :: rest' =>
            if hi == 93 && rest'.isEmpty then
              bracketItemsFuel fuel negated (BracketItem.single b :: BracketItem.single 45 :: acc) bs
            else bracketItemsFuel fuel negated (BracketItem.range b hi :: acc) rest'
          | [] => bracketItemsFuel fuel negated (BracketItem.single b :: BracketItem.single 45 :: acc) bs
        else bracketItemsFuel fuel negated (BracketItem.single b :: acc) bs
      | [] => none

/-- Parse bracket items until the closing `]`. -/
def bracketItems (negated : Bool) (acc : List BracketItem) (l : List UInt8) :
    Option (GlobTok × List UInt8) :=
  bracketItemsFuel (l.length + 1) negated acc l

/-- Read a `[...]` class from raw bytes. Returns `none` when the class
is unterminated or empty. The first member byte is literal even
when it is `]`; a leading `^` or `!` negates. -/
def bracketFromBytes : List UInt8 → Option (GlobTok × List UInt8)
  | [] => none
  | b :: bs =>
    if b == 93 then none
    else if b == 94 || b == 33 then
      match bs with
      | [] => none
      | _ :: _ => bracketItems true [] bs
    else bracketItems false [] (b :: bs)

/-- Parse a bracket class from its parts, with negation already
decided. The parts are flattened to bytes and parsed as a bracket
body, so `[:name:]` and `[[.c.]]` sequences inside a literal are
recognized wherever they appear. -/
def bracketTokFrom (negated : Bool) (parts : List WordPart) : Option GlobTok :=
  match bracketBytes parts with
  | none => none
  | some bytes => match bracketItems negated [] (bytes ++ [93]) with
    | some (tok, []) => some tok
    | _ => none

/-- Parse a bracket class from its parts. The parser keeps a
leading `!`/`^` inside the parts, so it is peeled here. A class
whose first member is itself a nested `.bracket` part
(`[[:alpha:][:digit:]]`, `[[.a.][:digit:]]`) has no leading
literal to peel, so it is read as an unnegated class. -/
def bracketTok (parts : List WordPart) : Option GlobTok :=
  match parts with
  | .literal first :: ps =>
    if first.toList.head? == some 94 || first.toList.head? == some 33 then
      bracketTokFrom true ((if first.toList.length = 1 then [] else
        [.literal (first.toList.drop 1).toByteArray]) ++ ps)
    else bracketTokFrom false parts
  | .bracket _ :: _ => bracketTokFrom false parts
  | _ => none

/-- Compile raw expanded pattern bytes as glob syntax, with fuel.
The bytes come from an unquoted expansion, so `*`, `?` and `[...]`
are operators again. Every recursive call consumes one unit of fuel,
which the caller supplies as the byte length plus one. -/
def compileBytesFuel : Nat → List UInt8 → Option (List GlobTok)
  | 0, _ => none
  | _ + 1, [] => some []
  | fuel + 1, b :: bs =>
    if b == 42 then Option.map (GlobTok.all :: ·) (compileBytesFuel fuel bs)
    else if b == 63 then Option.map (GlobTok.any :: ·) (compileBytesFuel fuel bs)
    else if b == 91 then
      match bracketFromBytes bs with
      | some (tok, rest) => Option.map (tok :: ·) (compileBytesFuel fuel rest)
      | none => none
    else Option.map (GlobTok.lit b :: ·) (compileBytesFuel fuel bs)

/-- Compile raw expanded pattern bytes as glob syntax. -/
def compileBytes (l : List UInt8) : Option (List GlobTok) :=
  compileBytesFuel (l.length + 1) l

/-- Uppercase the first character of a byte run, returning the
converted character and the rest of the run. A Latin-1 letter
consumes both of its bytes. -/
def upperOne : List UInt8 → List UInt8 × List UInt8
  | [] => ([], [])
  | [b] => ([upperOr b], [])
  | b :: b' :: rest =>
    if latin1Lead b && latin1Letter? b' then (upperPair b b', rest)
    else ([upperOr b], b' :: rest)

/-- Lowercase the first character of a byte run, returning the
converted character and the rest of the run. -/
def lowerOne : List UInt8 → List UInt8 × List UInt8
  | [] => ([], [])
  | [b] => ([lowerOr b], [])
  | b :: b' :: rest =>
    if latin1Lead b && latin1Letter? b' then (lowerPair b b', rest)
    else ([lowerOr b], b' :: rest)

/-- Toggle the first character of a byte run, returning the
converted character and the rest of the run. -/
def toggleOne : List UInt8 → List UInt8 × List UInt8
  | [] => ([], [])
  | [b] => ([toggleByte b], [])
  | b :: b' :: rest =>
    if latin1Lead b && latin1Letter? b' then (togglePair b b', rest)
    else ([toggleByte b], b' :: rest)

/-- The rest returned by a one-character converter is no longer than
the input. -/
theorem upperOne_length_le (bs : List UInt8) : (upperOne bs).2.length ≤ bs.length := by
  cases bs with
  | nil => simp [upperOne]
  | cons b bs' =>
    cases bs' with
    | nil => simp [upperOne]
    | cons b' rest =>
      show (if latin1Lead b && latin1Letter? b' then (upperPair b b', rest)
            else ([upperOr b], b' :: rest)).2.length ≤ (b :: b' :: rest).length
      split <;> simp <;> omega

theorem lowerOne_length_le (bs : List UInt8) : (lowerOne bs).2.length ≤ bs.length := by
  cases bs with
  | nil => simp [lowerOne]
  | cons b bs' =>
    cases bs' with
    | nil => simp [lowerOne]
    | cons b' rest =>
      show (if latin1Lead b && latin1Letter? b' then (lowerPair b b', rest)
            else ([lowerOr b], b' :: rest)).2.length ≤ (b :: b' :: rest).length
      split <;> simp <;> omega

theorem toggleOne_length_le (bs : List UInt8) : (toggleOne bs).2.length ≤ bs.length := by
  cases bs with
  | nil => simp [toggleOne]
  | cons b bs' =>
    cases bs' with
    | nil => simp [toggleOne]
    | cons b' rest =>
      show (if latin1Lead b && latin1Letter? b' then (togglePair b b', rest)
            else ([toggleByte b], b' :: rest)).2.length ≤ (b :: b' :: rest).length
      split <;> simp <;> omega

/-- Apply uppercasing or lowercasing to a value, first character only
when `all` is false, matching characters only when a pattern is
given, and every character when the pattern is absent. A match
converts only the matched character, then recurses on the rest. -/
def applyCaseFuel : Nat → Bool → Bool → Option (List GlobTok) → List UInt8 → List UInt8
  | 0, _, _, _, _ => []
  | _ + 1, _, _, _, [] => []
  | fuel + 1, upper, all, pat, b :: bs =>
    match pat with
    | none =>
      if all then (if upper then upperChar else lowerChar) (b :: bs)
      else match (if upper then upperOne else lowerOne) (b :: bs) with
        | (head, rest) => head ++ rest
    | some toks =>
      if patternMatchesHead toks (b :: bs) then
        match (if upper then upperOne else lowerOne) (b :: bs) with
        | (head, rest) => head ++ if all then applyCaseFuel fuel upper true (some toks) rest else rest
      else if all then b :: applyCaseFuel fuel upper true (some toks) bs
      else b :: bs

/-- Apply uppercasing or lowercasing to a value. -/
def applyCase (upper all : Bool) (pat : Option (List GlobTok)) (v : List UInt8) :
    List UInt8 :=
  applyCaseFuel (v.length + 1) upper all pat v

/-- The rest returned by a one-character converter is strictly
shorter than the input run. -/
theorem upperOne_length_lt (bs : List UInt8) (hb : bs ≠ []) :
    (upperOne bs).2.length < bs.length := by
  cases bs with
  | nil => simp at hb
  | cons b bs' =>
    cases bs' with
    | nil => simp [upperOne]
    | cons b' rest =>
      show (if latin1Lead b && latin1Letter? b' then (upperPair b b', rest)
            else ([upperOr b], b' :: rest)).2.length < (b :: b' :: rest).length
      split <;> simp <;> omega

theorem lowerOne_length_lt (bs : List UInt8) (hb : bs ≠ []) :
    (lowerOne bs).2.length < bs.length := by
  cases bs with
  | nil => simp at hb
  | cons b bs' =>
    cases bs' with
    | nil => simp [lowerOne]
    | cons b' rest =>
      show (if latin1Lead b && latin1Letter? b' then (lowerPair b b', rest)
            else ([lowerOr b], b' :: rest)).2.length < (b :: b' :: rest).length
      split <;> simp <;> omega

theorem toggleOne_length_lt (bs : List UInt8) (hb : bs ≠ []) :
    (toggleOne bs).2.length < bs.length := by
  cases bs with
  | nil => simp at hb
  | cons b bs' =>
    cases bs' with
    | nil => simp [toggleOne]
    | cons b' rest =>
      show (if latin1Lead b && latin1Letter? b' then (togglePair b b', rest)
            else ([toggleByte b], b' :: rest)).2.length < (b :: b' :: rest).length
      split <;> simp <;> omega

/-- Extra fuel changes nothing once the fuel exceeds the value's
length. -/
theorem applyCaseFuel_succ (upper : Bool) :
    ∀ {fuel} (all : Bool) (pat : Option (List GlobTok)) (v : List UInt8), v.length < fuel →
      applyCaseFuel (fuel + 1) upper all pat v = applyCaseFuel fuel upper all pat v := by
  intro fuel
  induction fuel with
  | zero => intro all pat v hv; omega
  | succ fuel ih =>
    intro all pat v hv
    cases v with
    | nil => rfl
    | cons b bs =>
      cases pat with
      | none => cases all <;> rfl
      | some toks =>
        cases hpat : patternMatchesHead toks (b :: bs) with
        | false =>
          cases all with
          | false => rfl
          | true =>
            rw [applyCaseFuel.eq_4, applyCaseFuel.eq_4, hpat]
            simp only [reduceIte, Bool.false_eq_true]
            rw [ih true (some toks) bs (by simp at hv; omega)]
        | true =>
          cases all with
          | false => rfl
          | true =>
            rw [applyCaseFuel.eq_4, applyCaseFuel.eq_4, hpat]
            simp only [reduceIte, if_true]
            cases h : (if upper then upperOne else lowerOne) (b :: bs) with
            | mk head rest =>
              have hle : rest.length < (b :: bs).length := by
                have h1 : ((if upper then upperOne else lowerOne) (b :: bs)).2.length <
                    (b :: bs).length := by
                  split
                  · exact upperOne_length_lt _ (by simp)
                  · exact lowerOne_length_lt _ (by simp)
                rw [h] at h1
                exact h1
              rw [ih true (some toks) rest (by omega)]

/-- Toggle the case of a value, first character only when `all` is
false, matching characters only when a pattern is given, and every
character when the pattern is absent. A match converts only the
matched character, then recurses on the rest. -/
def toggleApplyFuel : Nat → Bool → Option (List GlobTok) → List UInt8 → List UInt8
  | 0, _, _, _ => []
  | _ + 1, _, _, [] => []
  | fuel + 1, all, pat, b :: bs =>
    match pat with
    | none =>
      if all then toggleChar (b :: bs)
      else match toggleOne (b :: bs) with
        | (head, rest) => head ++ rest
    | some toks =>
      if patternMatchesHead toks (b :: bs) then
        match toggleOne (b :: bs) with
        | (head, rest) => head ++ if all then toggleApplyFuel fuel true (some toks) rest else rest
      else if all then b :: toggleApplyFuel fuel true (some toks) bs
      else b :: bs

/-- Toggle the case of a value. -/
def toggleApply (all : Bool) (pat : Option (List GlobTok)) (v : List UInt8) :
    List UInt8 :=
  toggleApplyFuel (v.length + 1) all pat v

/-- Extra fuel changes nothing once the fuel exceeds the value's
length. -/
theorem toggleApplyFuel_succ :
    ∀ {fuel} (all : Bool) (pat : Option (List GlobTok)) (v : List UInt8), v.length < fuel →
      toggleApplyFuel (fuel + 1) all pat v = toggleApplyFuel fuel all pat v := by
  intro fuel
  induction fuel with
  | zero => intro all pat v hv; omega
  | succ fuel ih =>
    intro all pat v hv
    cases v with
    | nil => rfl
    | cons b bs =>
      cases pat with
      | none => cases all <;> rfl
      | some toks =>
        cases hpat : patternMatchesHead toks (b :: bs) with
        | false =>
          cases all with
          | false => rfl
          | true =>
            rw [toggleApplyFuel.eq_4, toggleApplyFuel.eq_4, hpat]
            simp only [reduceIte, Bool.false_eq_true]
            rw [ih true (some toks) bs (by simp at hv; omega)]
        | true =>
          cases all with
          | false => rfl
          | true =>
            rw [toggleApplyFuel.eq_4, toggleApplyFuel.eq_4, hpat]
            simp only [reduceIte, if_true]
            cases h : toggleOne (b :: bs) with
            | mk head rest =>
              have hle : rest.length < (b :: bs).length := by
                have h1 := toggleOne_length_lt (b :: bs) (by simp)
                rw [h] at h1
                exact h1
              rw [ih true (some toks) rest (by omega)]

/-- The conversion maps fix every byte they do not convert. -/
theorem upperByte_of_not_lower (b : UInt8) (h : ¬ (97 ≤ b.toNat ∧ b.toNat ≤ 122)) :
    upperByte b = none := by simp [upperByte, h]

theorem lowerByte_of_not_upper (b : UInt8) (h : ¬ (65 ≤ b.toNat ∧ b.toNat ≤ 90)) :
    lowerByte b = none := by simp [lowerByte, h]

theorem upperByte_ascii (b : UInt8) (h : 97 ≤ b.toNat ∧ b.toNat ≤ 122) :
    upperByte b = some (b - 32) := by simp [upperByte, h]

theorem lowerByte_ascii (b : UInt8) (h : 65 ≤ b.toNat ∧ b.toNat ≤ 90) :
    lowerByte b = some (b + 32) := by simp [lowerByte, h]

theorem upperChar_nil : upperChar [] = [] := rfl

theorem lowerChar_nil : lowerChar [] = [] := rfl

theorem toggleChar_nil : toggleChar [] = [] := rfl

/-- `upperChar` on a single ASCII letter. -/
theorem upperChar_single (b : UInt8) (h : 97 ≤ b.toNat ∧ b.toNat ≤ 122) :
    upperChar [b] = [b - 32] := by
  show [upperOr b] = [b - 32]
  congr 1
  unfold upperOr
  rw [upperByte_ascii b h]
  simp

/-- `lowerChar` on a single ASCII letter. -/
theorem lowerChar_single (b : UInt8) (h : 65 ≤ b.toNat ∧ b.toNat ≤ 90) :
    lowerChar [b] = [b + 32] := by
  show [lowerOr b] = [b + 32]
  congr 1
  unfold lowerOr
  rw [lowerByte_ascii b h]
  simp

/-- `toggleChar` on a single ASCII lowercase letter. -/
theorem toggleChar_single (b : UInt8) (h : 97 ≤ b.toNat ∧ b.toNat ≤ 122) :
    toggleChar [b] = [b - 32] := by
  show [toggleByte b] = [b - 32]
  congr 1
  unfold toggleByte
  rw [upperByte_ascii b h]
  simp

theorem toggleChar_single_upper (b : UInt8) (h : 65 ≤ b.toNat ∧ b.toNat ≤ 90) :
    toggleChar [b] = [b + 32] := by
  show [toggleByte b] = [b + 32]
  congr 1
  unfold toggleByte
  have h2 : upperByte b = none := by
    unfold upperByte
    have h97 : decide (97 ≤ b.toNat) = false := by
      rw [decide_eq_false_iff_not]
      omega
    rw [h97]
    simp
  rw [h2, lowerByte_ascii b h]
  simp

/-- A literal token matches exactly its byte. -/
theorem tokMatches_lit {b c : UInt8} : tokMatches (.lit b) c = (b == c) := rfl

/-- `star` and `question` match every byte. -/
theorem tokMatches_any (c : UInt8) : tokMatches .any c = true := rfl

theorem tokMatches_all (c : UInt8) : tokMatches .all c = true := rfl

/-- The empty pattern matches nothing. -/
theorem patternMatchesHead_nil (value : List UInt8) :
    patternMatchesHead [] value = false := by cases value <;> rfl

/-- A single literal token matches the head byte. -/
theorem patternMatchesHead_single {b c : UInt8} {rest : List UInt8} :
    patternMatchesHead [.lit b] (c :: rest) = (b == c) := by
  simp [patternMatchesHead, singleCharMatch, tokMatches]

/-- An absent pattern converts only the first character when `all` is
false: the head is converted by the one-character map and the rest
is returned unchanged. -/
theorem applyCase_none_first {upper : Bool} {b : UInt8} {bs : List UInt8} :
    applyCase upper false none (b :: bs) =
      match (if upper then upperOne else lowerOne) (b :: bs) with
      | (head, rest) => head ++ rest := by
  rw [applyCase.eq_def]
  cases upper <;> rfl

/-- An absent pattern converts every byte when `all` is true. -/
theorem applyCase_none_all {upper : Bool} {v : List UInt8} :
    applyCase upper true none v = (if upper then upperChar else lowerChar) v := by
  cases upper <;> cases v <;> rfl

/-- A present pattern that does not match the head leaves the head
unchanged and recurses when `all` is true. -/
theorem applyCase_of_not_match {upper : Bool} {toks : List GlobTok}
    {b : UInt8} {bs : List UInt8} (h : patternMatchesHead toks (b :: bs) = false) :
    applyCase upper true (some toks) (b :: bs) =
      b :: applyCase upper true (some toks) bs := by
  rw [applyCase.eq_def, applyCaseFuel.eq_4, h]
  simp only [reduceIte, Bool.false_eq_true, List.length_cons]
  rw [applyCase.eq_def]

/-- A present pattern that matches the head converts the head when
`all` is false. -/
theorem applyCase_of_match_first {upper : Bool} {toks : List GlobTok}
    {b : UInt8} {bs : List UInt8} (h : patternMatchesHead toks (b :: bs) = true) :
    applyCase upper false (some toks) (b :: bs) =
      match (if upper then upperOne else lowerOne) (b :: bs) with
      | (head, rest) => head ++ rest := by
  rw [applyCase.eq_def, applyCaseFuel.eq_4, h]
  simp only [reduceIte, if_neg (by simp : ¬ (false : Bool) = true)]

end BashLean.Semantics
