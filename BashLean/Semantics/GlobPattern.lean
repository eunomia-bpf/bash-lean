import BashLean.Semantics.CaseConversion

/-!
# Glob-pattern matching for `${NAME#pat}` and `${NAME/pat/repl}`

The bytewise glob matcher behind pattern removal and replacement in
`StaticWord`. A pattern is a compiled list of `GlobTok`s (see
`CaseConversion`): literals, `?` (one byte), `*` (any byte run) and
bracket classes. Matching is over the raw UTF-8 bytes of the value,
exactly as the compiled case-conversion patterns match one byte, so
multi-byte characters are matched byte by byte, as Bash does in the
C locale.

Removal needs the shortest and longest prefix or suffix match;
replacement needs the longest match at the first position where the
pattern matches, and the non-overlapping chain of such matches.
An empty match is a genuine match: `*` matches the empty run, which
Bash reports for `${X/*/repl}` and `${X//*/repl}` on an empty value.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser

/-- A single-token match attempt: `some` of the remaining value when
the token consumes one byte, `none` when it does not. The whole-word
wildcard `all` is only ever used through `globMatchExact`, so it
never matches here. -/
def tokStep (t : GlobTok) (v : List UInt8) : Option (List UInt8) :=
  match t, v with
  | .lit b, c :: cs => if b == c then some cs else none
  | .any, _ :: cs => some cs
  | .all, _ => none
  | .bracket negated members, c :: cs =>
    if bracketMatch negated members c then some cs else none
  | _, [] => none

/-- Whether the pattern matches the whole of `v`. A `*` token consumes
any prefix of the remaining value, tried at every split. -/
def globMatchExact : List GlobTok → List UInt8 → Bool
  | [], [] => true
  | [], _ :: _ => false
  | .all :: rest, v =>
    (List.range (v.length + 1)).any fun n => globMatchExact rest (v.drop n)
  | t :: rest, v =>
    match tokStep t v with
    | some vs => globMatchExact rest vs
    | none => false

/-- The shortest prefix of `v` the pattern matches, in bytes, or
`none` when no prefix matches. -/
def globShortest (toks : List GlobTok) (v : List UInt8) : Option Nat :=
  (List.range (v.length + 1)).find? fun n => globMatchExact toks (v.take n)

/-- The longest prefix of `v` the pattern matches, in bytes, or
`none` when no prefix matches. -/
def globLongest (toks : List GlobTok) (v : List UInt8) : Option Nat :=
  (List.range (v.length + 1)).reverse.find?
    fun n => globMatchExact toks (v.take n)

/-- The shortest suffix of `v` the pattern matches, in bytes. A
pattern matches a suffix of length `n` exactly when its reversal
matches the length-`n` prefix of the reversed value. -/
def globShortestSuffix (toks : List GlobTok) (v : List UInt8) : Option Nat :=
  globShortest toks.reverse v.reverse

/-- The longest suffix of `v` the pattern matches, in bytes. -/
def globLongestSuffix (toks : List GlobTok) (v : List UInt8) : Option Nat :=
  globLongest toks.reverse v.reverse

/-- Remove the shortest or longest prefix match of a glob pattern
from `v`; `v` is unchanged when the pattern matches no prefix. -/
def globRemovePrefix (toks : List GlobTok) (longest : Bool) (v : List UInt8) :
    List UInt8 :=
  v.drop ((if longest then globLongest toks v else globShortest toks v).getD 0)

/-- Remove the shortest or longest suffix match of a glob pattern
from `v`; `v` is unchanged when the pattern matches no suffix. -/
def globRemoveSuffix (toks : List GlobTok) (longest : Bool) (v : List UInt8) :
    List UInt8 :=
  v.take (v.length - ((if longest then globLongestSuffix toks v
    else globShortestSuffix toks v).getD 0))

/-- Replace the longest glob match at the first position where the
pattern matches, or leave `v` unchanged when it matches nowhere.
`subst` turns the matched bytes into replacement bytes, so an
unquoted `&` in the replacement stands for the match. -/
def globReplaceFirst (toks : List GlobTok) (subst : List UInt8 → List UInt8) :
    List UInt8 → List UInt8
  | [] => match globLongest toks [] with
          | some _ => subst []
          | none => []
  | b :: bs =>
    match globLongest toks (b :: bs) with
    | some (n + 1) => subst ((b :: bs).take (n + 1)) ++ (b :: bs).drop (n + 1)
    | some 0 => subst [] ++ (b :: bs)
    | none => b :: globReplaceFirst toks subst bs
termination_by v => v.length
decreasing_by
  all_goals
    simp only [List.length_cons, List.length_drop]
    omega

/-- Replace every non-overlapping glob match in `v`, using the
longest match at each position and resuming after it. When the
pattern matches no prefix at a position, the head byte is emitted
verbatim and scanning advances by one byte. `consumed` records that
the previous step consumed a match ending exactly at the end of the
value, so the empty match there is not reported twice: `${X//*/X}`
on `"ab"` is `X`, while on `""` it is `X` through the empty-value
case. -/
def globReplaceAll (toks : List GlobTok) (subst : List UInt8 → List UInt8) :
    List UInt8 → Bool → List UInt8
  | [], consumed =>
    if consumed then []
    else match globLongest toks [] with
         | some _ => subst []
         | none => []
  | b :: bs, _ =>
    match globLongest toks (b :: bs) with
    | some (n + 1) => subst ((b :: bs).take (n + 1)) ++
        globReplaceAll toks subst ((b :: bs).drop (n + 1)) true
    | some 0 => subst [] ++ b :: globReplaceAll toks subst bs false
    | none => b :: globReplaceAll toks subst bs false
termination_by v _ => v.length
decreasing_by
  all_goals
    simp only [List.length_cons, List.length_drop]
    omega

/-- Replace a glob pattern according to the mode: the first match,
every non-overlapping match, or the occurrence anchored at the
start or end of the value. Anchored matches are the longest, as
Bash takes for `${X/#pat/repl}` and `${X/%pat/repl}`. -/
def globReplaceMode : ReplaceMode → List GlobTok → (List UInt8 → List UInt8) →
    List UInt8 → List UInt8
  | .first, toks, subst, value => globReplaceFirst toks subst value
  | .all, toks, subst, value => globReplaceAll toks subst value false
  | .anchored .start, toks, subst, value =>
    match globLongest toks value with
    | some n => subst (value.take n) ++ value.drop n
    | none => value
  | .anchored .finish, toks, subst, value =>
    match globLongestSuffix toks value with
    | some n => value.take (value.length - n) ++ subst (value.drop (value.length - n))
    | none => value

/-- A glob pattern is statically usable when it is nonempty and every
token is one of the forms the matcher decides: literals, `?`, `*`
and bracket classes whose members are plain ASCII bytes. A bracket
containing `[`, `\` or a non-ASCII byte may start a POSIX class or
collating element, which the matcher does not model. -/
def globPatternOk (toks : List GlobTok) : Bool :=
  !toks.isEmpty && toks.all (fun t => match t with
    | .lit b => b < 128
    | .any | .all => true
    | .bracket _ members => members.all fun b => b < 128 && b != 91 && b != 92)

/-- The empty pattern matches only the empty value. -/
theorem globMatchExact_nil (v : List UInt8) :
    globMatchExact [] v = (v == []) := by
  cases v <;> rfl

/-- The empty pattern matches exactly the empty list. -/
theorem globMatchExact_nil_iff (v : List UInt8) :
    globMatchExact [] v = v.isEmpty := by
  cases v <;> rfl

/-- A lone `*` matches every value. -/
theorem globMatchExact_all (v : List UInt8) : globMatchExact [.all] v = true := by
  unfold globMatchExact
  rw [List.any_eq_true]
  refine ⟨v.length, by simp [List.mem_range], ?_⟩
  have h : v.drop v.length = [] := by simp
  rw [h]
  rfl

/-- A lone literal matches exactly its own byte. -/
theorem globMatchExact_lit {b c : UInt8} {rest : List UInt8} :
    globMatchExact [.lit b] (c :: rest) = (b == c && rest == []) := by
  unfold globMatchExact tokStep
  by_cases hbc : b == c
  · simp [hbc, globMatchExact_nil_iff]
  · simp [hbc]

/-- The shortest prefix matched by a lone `*` is empty. -/
theorem globShortest_all (v : List UInt8) : globShortest [.all] v = some 0 := by
  unfold globShortest
  simp [globMatchExact]

/-- The shortest prefix matched by a lone `?` is one byte, when any
byte is present. -/
theorem globShortest_any {b : UInt8} {bs : List UInt8} :
    globShortest [.any] (b :: bs) = some 1 := by
  unfold globShortest
  simp [globMatchExact, tokStep]

/-- The longest prefix matched by a lone `*` is the whole value. -/
theorem globLongest_all (v : List UInt8) : globLongest [.all] v = some v.length := by
  unfold globLongest
  induction v with
  | nil => rfl
  | cons b bs ih =>
    have h : (List.range ((b :: bs).length + 1)).reverse =
        (bs.length + 1) :: (List.range (bs.length + 1)).reverse := by
      have h1 : (b :: bs).length = bs.length + 1 := rfl
      rw [h1, List.range_succ, List.reverse_append, List.reverse_singleton, List.cons_append]
      simp
    rw [h, List.find?_cons]
    simp [globMatchExact_all]

/-- Removing the longest prefix match of a lone `*` empties the value. -/
theorem globRemovePrefix_all_longest (v : List UInt8) :
    globRemovePrefix [.all] true v = [] := by
  rw [globRemovePrefix, globLongest_all]
  simp

end BashLean.Semantics
