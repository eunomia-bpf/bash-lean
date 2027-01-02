import BashLean.Parser.Parser

/-!
# Case-conversion maps and single-character patterns

The pure core of `${NAME^pat}` / `${NAME^^pat}` / `${NAME,pat}` /
`${NAME,,pat}` / `${NAME~pat}` / `${NAME~~pat}`: bytewise case maps
over ASCII and Latin-1 letters, and a compiled single-character
glob pattern. The operand compilation and environment lookup live in
`BashLean.Semantics.StaticWord`, which expands unquoted expansions
first and reads their bytes as glob syntax again, as Bash does.

Conversion is bytewise over the value's UTF-8 bytes. An empty compiled
pattern matches no character, so case conversion and toggling leave the
value unchanged. How Bash converts
a letter outside ASCII depends on the locale, which `Env` does not
determine, so `caseSupported` admits only ASCII values. It also admits
only patterns whose single-character match is certain, plus the empty
pattern, which matches no character and so leaves the value unchanged.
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

/-- A compiled single-character glob token: a literal byte, the
single-character wildcard, the whole-word wildcard, or a bracket
class. The bracket class keeps its raw member bytes, with the
`^`/`!` negation flag already peeled off. -/
inductive GlobTok where
  | lit (b : UInt8)
  | any
  | all
  | bracket (negated : Bool) (members : List UInt8)
  deriving Repr, DecidableEq

/-- Read a bracket class's member list from raw bytes: a `-` between
two members is a range, a `-` at the start or end is a literal
member, and a reversed range matches nothing. -/
def bracketMembers : List UInt8 → List (UInt8 × UInt8)
  | [] => []
  | [b] => [(b, b)]
  | b :: [b'] => [(b, b), (b', b')]
  | b :: b' :: b'' :: rest =>
    if b' == 45 then (b, b'') :: bracketMembers rest
    else (b, b) :: bracketMembers (b' :: b'' :: rest)

/-- Whether a byte is a member of a bracket class, ignoring negation. -/
def bracketContains (members : List (UInt8 × UInt8)) (b : UInt8) : Bool :=
  members.any fun (lo, hi) => lo ≤ b && b ≤ hi

/-- Whether a bracket class matches a byte: membership, flipped by
negation. -/
def bracketMatch (negated : Bool) (members : List UInt8) (b : UInt8) : Bool :=
  let m := bracketContains (bracketMembers members) b
  if negated then !m else m

/-- Whether a compiled pattern matches a single value byte. A `star`
token matches any byte, including a literal `*`. -/
def tokMatches : GlobTok → UInt8 → Bool
  | .lit b, c => b == c
  | .any, _ => true
  | .all, _ => true
  | .bracket negated members, c => bracketMatch negated members c

/-- Whether a compiled pattern matches the head byte of a value. The
empty pattern matches nothing. -/
def patternMatchesHead : List GlobTok → List UInt8 → Bool
  | [], _ => false
  | _ :: _, [] => false
  | t :: _, c :: _ => tokMatches t c

/-- The bytes of a bracket class's parts. A quoted or escaped member is
rejected: in `[a\-c]` Bash reads the `-` as a member, not as a range. -/
def bracketPartBytes : List WordPart → Option (List UInt8)
  | [] => some []
  | .literal b :: ps => (bracketPartBytes ps).map (b.toList ++ ·)
  | .continuation :: ps => bracketPartBytes ps
  | _ :: _ => none

/-- Compile the parts of a bracket class into a token. The parser keeps a
leading `!`/`^` inside the parts, so it is peeled here. -/
def bracketTok (parts : List WordPart) : Option GlobTok :=
  (bracketPartBytes parts).map fun bs =>
    if bs.head? == some 94 || bs.head? == some 33 then .bracket true (bs.drop 1)
    else .bracket false bs

/-- Is the match of this token certain? A `[` or `\` inside a bracket class
may start a class such as `[:alpha:]` or quote the next member. -/
def tokSupported : GlobTok → Bool
  | .lit b => b < 128
  | .any | .all => true
  | .bracket _ members => members.all fun b => b < 128 && b != 91 && b != 92

/-- Does the model convert this value with this pattern as Bash does? The value
must be ASCII. Bash matches the pattern against one whole character, so a
pattern of several tokens is rejected: most match nothing, but `a*` and
extended globs such as `+(a)` can match. -/
def caseSupported (pat : Option (List GlobTok)) (v : List UInt8) : Bool :=
  v.all (· < 128) && match pat with
    | none => true
    | some [] => true
    | some [t] => tokSupported t
    | some _ => false

/-- Scan a bracket class's members after its first member byte,
accumulating `acc` in reverse. A `]` closes the class; running out
of bytes rejects it. -/
def bracketScan (negated : Bool) (acc : List UInt8) : List UInt8 → Option (GlobTok × List UInt8)
  | [] => none
  | b :: bs =>
    if b == 93 then some (.bracket negated acc.reverse, bs)
    else bracketScan negated (b :: acc) bs

/-- The tail returned by a successful `bracketScan` is no longer
than its input. -/
theorem bracketScan_length_le {negated : Bool} {acc l : List UInt8}
    {tok : GlobTok} {rest : List UInt8}
    (h : bracketScan negated acc l = some (tok, rest)) : rest.length ≤ l.length := by
  induction l generalizing acc with
  | nil => simp [bracketScan] at h
  | cons b bs ih =>
    simp only [bracketScan] at h
    split at h
    · injection h with hrest
      have := congrArg Prod.snd hrest
      simp at this
      subst this
      simp
    · have := ih h
      simp only [List.length_cons]
      omega

/-- Read a bracket class body after the opening `[` and any
negation flag. The first byte is a member even when it is `]`;
an empty class rejects. -/
def bracketBody (negated : Bool) : List UInt8 → Option (GlobTok × List UInt8)
  | [] => none
  | b :: bs =>
    if b == 93 then none
    else bracketScan negated [b] bs

/-- The tail returned by a successful `bracketBody` is no longer
than its input. -/
theorem bracketBody_length_le {negated : Bool} {l : List UInt8}
    {tok : GlobTok} {rest : List UInt8}
    (h : bracketBody negated l = some (tok, rest)) : rest.length ≤ l.length := by
  cases l with
  | nil => simp [bracketBody] at h
  | cons b bs =>
    simp only [bracketBody] at h
    split at h
    · simp at h
    · have := bracketScan_length_le h
      simp only [List.length_cons]
      omega

/-- Read a `[...]` class from raw bytes. Returns `none` when the class
is unterminated or empty. -/
def bracketFromBytes : List UInt8 → Option (GlobTok × List UInt8)
  | [] => none
  | b :: bs =>
    if b == 93 then none
    else if b == 94 || b == 33 then bracketBody true bs
    else bracketBody false (b :: bs)

/-- The tail returned by a successful `bracketFromBytes` is no longer
than its input. -/
theorem bracketFromBytes_length_le {bs : List UInt8} {tok : GlobTok} {rest : List UInt8}
    (h : bracketFromBytes bs = some (tok, rest)) : rest.length ≤ bs.length := by
  cases bs with
  | nil => simp [bracketFromBytes] at h
  | cons b bs' =>
    simp only [bracketFromBytes] at h
    split at h
    · simp at h
    · split at h
      · have := bracketBody_length_le h
        simp only [List.length_cons]
        omega
      · have := bracketBody_length_le h
        simp only [List.length_cons]
        omega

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
    patternMatchesHead [.lit b] (c :: rest) = (b == c) := rfl

/-- An empty pattern matches no head, so case conversion leaves every
character unchanged, doubled or not. -/
theorem applyCase_empty (upper all : Bool) (v : List UInt8) :
    applyCase upper all (some []) v = v := by
  induction v generalizing all with
  | nil => rfl
  | cons b bs ih =>
    show applyCaseFuel (bs.length + 1 + 1) upper all (some []) (b :: bs) = b :: bs
    rw [applyCaseFuel.eq_4, patternMatchesHead_nil]
    by_cases hall : all = true
    · subst hall
      rw [if_neg (by decide : ¬ (false = true)), if_pos rfl, ← applyCase.eq_def, ih true]
    · simp only [if_neg (by omega : ¬ all = true), if_neg (by decide : ¬ (false = true))]

/-- An empty pattern matches no head, so toggling leaves every
character unchanged, doubled or not. -/
theorem toggleApply_empty (all : Bool) (v : List UInt8) : toggleApply all (some []) v = v := by
  induction v generalizing all with
  | nil => rfl
  | cons b bs ih =>
    show toggleApplyFuel (bs.length + 1 + 1) all (some []) (b :: bs) = b :: bs
    rw [toggleApplyFuel.eq_4, patternMatchesHead_nil]
    by_cases hall : all = true
    · subst hall
      rw [if_neg (by decide : ¬ (false = true)), if_pos rfl, ← toggleApply.eq_def, ih true]
    · simp only [if_neg (by omega : ¬ all = true), if_neg (by decide : ¬ (false = true))]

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
