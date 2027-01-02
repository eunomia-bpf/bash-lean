import BashLean.Semantics.StaticWord
import BashLean.Semantics.StaticWordProofs

/-!
# Heredoc and here-string bodies

A literal heredoc supplies its bytes directly. An expandable heredoc
uses `expandParts` from `BashLean.Semantics.StaticWord`. The parser
handles tab stripping for `<<-`.

A Bash 5.2 here-string supplies a single string. Unquoted scalar values
keep their whitespace, including newlines, regardless of IFS. Pattern
and brace syntax contribute punctuation without enumerating filenames
or alternatives. The enclosed parts still need to expand successfully.
The parser marks tilde sites before parameter expansion. The home,
working and previous directories come from the scalar environment.
User database and directory stack lookups remain unsupported.
Command or process substitution, arithmetic and other unsupported
expansions continue to return `none`.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS

/-- The bytes a heredoc body delivers to its input descriptor. -/
def hereBodyBytes (env : Env) (doc : HereDoc) : Option (List UInt8) :=
  match doc.body with
  | .literal b => some b.toList
  | .expandable parts => whenQuotedOk parts (expandParts env parts)

/-- A top-level parameter node. Here-strings do not need this check. -/
def unquotedParamPart : WordPart → Bool
  | .parameter _ => true
  | _ => false

private def globMark : GlobOp → String
  | .optional => "?"
  | .zeroOrMore => "*"
  | .oneOrMore => "+"
  | .exactlyOne => "@"
  | .except => "!"

private def tildeValue (env : Env) (stem : ByteArray) : WordPart :=
  if stem.isEmpty then
    match Env.lookup env "HOME" with
    | some home => .literal home.toUTF8
    | none => .tilde stem
  else if stem == "+".toUTF8 then .literal ((Env.lookup env "PWD").getD "~+").toUTF8
  else if stem == "-".toUTF8 then .literal ((Env.lookup env "OLDPWD").getD "~-").toUTF8
  else .tilde stem

/-- Resolve marked prefixes inside default operands. Leave selection of
the operand and all dynamic failures to the ordinary parameter expander. -/
private def resolveTildes (env : Env) : WordPart → WordPart
  | .tilde stem => tildeValue env stem
  | .parameter (.braced i p (.defaulting op colon ps)) =>
    .parameter (.braced i p (.defaulting op colon (ps.map (resolveTildes env))))
  | .doubleQuoted ps => .doubleQuoted (ps.map (resolveTildes env))
  | .localized ps => .localized (ps.map (resolveTildes env))
  | p => p
termination_by p => sizeOf p
decreasing_by all_goals decreasing_tactic

/-- A skipped default may itself contain a dynamic operand. Keep that
successful expansion intact without inspecting its operand. -/
private def prepareHerePart (env : Env) (p : WordPart) : WordPart :=
  if (expandPart env p).isSome then p else resolveTildes env p

/-- In a here-string the pattern and brace punctuation is data. Retain
the enclosed word parts for parameter expansion and quote removal. -/
def hereStringPart (env : Env) : WordPart → List WordPart
  | .star => [.literal "*".toUTF8]
  | .question => [.literal "?".toUTF8]
  | .bracket ps => .literal "[".toUTF8 :: ps.flatMap (hereStringPart env) ++ [.literal "]".toUTF8]
  | .alternatives a b rest =>
    .literal "{".toUTF8 :: a.flatMap (hereStringPart env) ++
      [.literal ",".toUTF8] ++ b.flatMap (hereStringPart env) ++
      rest.flatMap (fun ps => .literal ",".toUTF8 :: ps.flatMap (hereStringPart env)) ++
      [.literal "}".toUTF8]
  | .sequence a b step =>
    [.literal "{".toUTF8, .literal a, .literal "..".toUTF8, .literal b] ++
      (match step with | some c => [.literal "..".toUTF8, .literal c] | none => []) ++
      [.literal "}".toUTF8]
  | .extglob op ⟨first, rest⟩ =>
    .literal ((globMark op ++ "(").toUTF8) :: first.flatMap (hereStringPart env) ++
      rest.flatMap (fun ps => .literal "|".toUTF8 :: ps.flatMap (hereStringPart env)) ++
      [.literal ")".toUTF8]
  | p => [prepareHerePart env p]
termination_by p => sizeOf p
decreasing_by
  all_goals decreasing_tactic
  all_goals
    have : sizeOf ps < sizeOf rest := List.sizeOf_lt_of_mem (by assumption)
    omega

/-- Here-strings undergo neither word splitting nor filename expansion.
Append one newline even if the result is empty or already ends in one. -/
def hereStringBytes (env : Env) (w : Word) : Option (List UInt8) :=
  (expandParts env (w.parts.flatMap (hereStringPart env))).map (· ++ [10])

theorem hereBodyBytes_literal (env : Env) (b : ByteArray) :
    hereBodyBytes env
      ⟨false, ⟨⟨0, 0⟩, []⟩, ByteArray.empty, ⟨0, 0⟩, .literal b, none⟩ =
      some b.toList := rfl

theorem hereBodyBytes_expandable (env : Env) (parts : List WordPart)
    (ok : quotedPartsOk parts = true) :
    hereBodyBytes env
      ⟨false, ⟨⟨0, 0⟩, []⟩, ByteArray.empty, ⟨0, 0⟩, .expandable parts, none⟩ =
      expandParts env parts := by
  simp [hereBodyBytes, whenQuotedOk, ok]

/-- A dynamic body part rejects the whole heredoc. -/
theorem hereBodyBytes_glob_none (env : Env) :
    hereBodyBytes env
      ⟨false, ⟨⟨0, 0⟩, []⟩, ByteArray.empty, ⟨0, 0⟩, .expandable [.star], none⟩ =
      none := by
  simp [hereBodyBytes, whenQuotedOk, expandParts, expandPart]

/-- A top-level brace part: alternatives or a sequence. -/
def isBracePart : WordPart → Bool
  | .alternatives _ _ _ => true
  | .sequence _ _ _ => true
  | _ => false

/-- A non-brace part expands as a singleton list exactly when its
single-value expansion succeeds. -/
theorem expandPartList_eq_of_not_brace {env : Env} {p : WordPart}
    (hb : isBracePart p = false) :
    expandPartList env p = (expandPart env p).map fun x => [x] := by
  cases p with
  | alternatives _ _ _ => simp [isBracePart] at hb
  | sequence _ _ _ => simp [isBracePart] at hb
  | literal => simp [expandPartList, expandPart]
  | escaped => simp [expandPartList, expandPart]
  | continuation => simp [expandPartList, expandPart]
  | singleQuoted => simp [expandPartList, expandPart]
  | ansiCQuoted s =>
    cases h : Parser.decodeAnsiC s with
    | ok b => simp [expandPartList, expandPart, h]
    | error _ => simp [expandPartList, expandPart, h]
  | doubleQuoted x =>
    cases h : expandPart env (.doubleQuoted x) <;> simp [expandPartList, h]
  | localized x =>
    cases h : expandPart env (.localized x) <;> simp [expandPartList, h]
  | parameter x =>
    cases h : expandPart env (.parameter x) <;> simp [expandPartList, h]
  | arithmetic => simp [expandPart, expandPartList]
  | command => simp [expandPart, expandPartList]
  | process => simp [expandPart, expandPartList]
  | tilde => simp [expandPart, expandPartList]
  | star => simp [expandPart, expandPartList]
  | question => simp [expandPart, expandPartList]
  | bracket => simp [expandPart, expandPartList]
  | extglob => simp [expandPart, expandPartList]
  | unclosedExtglob => simp [expandPart, expandPartList]

/-- A brace-free list expands as a singleton list exactly when its
single-value expansion succeeds. -/
theorem expandPartsList_eq_of_not_brace {env : Env} {ps : List WordPart}
    (hb : ∀ p ∈ ps, isBracePart p = false) :
    expandPartsList env ps = (expandParts env ps).map fun x => [x] := by
  induction ps with
  | nil => simp [expandPartsList, expandParts]
  | cons p ps ih =>
    have hbp : isBracePart p = false := hb p (by simp)
    have hbs : ∀ q ∈ ps, isBracePart q = false := fun q hq => hb q (by simp [hq])
    rw [expandPartsList, expandParts, expandPartList_eq_of_not_brace hbp, ih hbs]
    cases expandPart env p <;> cases expandParts env ps <;> simp

/-- The ordinary static expansion, when available, is sufficient for a
brace-free word. In particular there is no extra premise about
unquoted parameters. -/
theorem hereStringBytes_of_static {env : Env} {w : Word} {bs : List UInt8}
    (h : staticWord? env w = some bs) (hb : ∀ p ∈ w.parts, isBracePart p = false) :
    hereStringBytes env w = some (bs ++ [10]) := by
  have hparts : expandParts env w.parts = some bs := by
    rw [staticWord?, expandPartsList_eq_of_not_brace hb] at h
    cases h' : expandParts env w.parts with
    | none => simp [h'] at h
    | some v => simp only [h'] at h; simp only [Option.map_some] at h; rw [h]
  suffices ∀ ps : List WordPart, ∀ v, expandParts env ps = some v →
      expandParts env (ps.flatMap (hereStringPart env)) = some v by
    rw [hereStringBytes, this w.parts bs hparts, Option.map_some]
  intro ps
  induction ps with
  | nil => exact fun _ h => h
  | cons p ps ih =>
    intro v hv
    cases hp : expandPart env p with
    | none => simp [expandParts, hp] at hv
    | some b =>
      have keep : hereStringPart env p = [p] := by
        have same : prepareHerePart env p = p := by simp [prepareHerePart, hp]
        cases p <;> simp [expandPart, hereStringPart, same] at hp ⊢
      cases hs : expandParts env ps with
      | none => simp [expandParts, hp, hs] at hv
      | some rest =>
        simp only [expandParts, hp, hs, Option.some.injEq] at hv
        rw [List.flatMap_cons, keep, ← hv]
        exact expandParts_cons hp (ih rest hs)

/-- A parsed home prefix contributes the entire binding as literal data
even if it contains further tilde prefixes or other shell syntax. -/
theorem hereStringBytes_home (env : Env) (s : Span) (xs ys : List WordPart)
    (home : String) (h : Env.lookup env "HOME" = some home) :
    hereStringBytes env ⟨s, xs ++ .tilde ByteArray.empty :: ys⟩ =
    hereStringBytes env ⟨s, xs ++ .literal home.toUTF8 :: ys⟩ := by
  have e : ByteArray.empty.isEmpty = true := rfl
  simp only [hereStringBytes, List.flatMap_append, List.flatMap_cons, hereStringPart,
    prepareHerePart, expandPart, Option.isSome_none, Option.isSome_some, resolveTildes,
    tildeValue, e, h, ↓reduceIte, Bool.false_eq_true]

/-- A part that passes the quote check has no tilde to resolve. -/
private theorem resolveTildes_eq (env : Env) (p : WordPart) (ok : quotedPartOk p = true) :
    resolveTildes env p = p := by
  have parts (ps : List WordPart)
      (h : ∀ x ∈ ps, quotedPartOk x = true → resolveTildes env x = x)
      (ok : quotedPartsOk ps = true) : ps.map (resolveTildes env) = ps := by
    induction ps with
    | nil => rfl
    | cons a ps ih =>
      rw [quotedPartsOk, Bool.and_eq_true] at ok
      rw [List.map_cons, h a (by simp) ok.1,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) ok.2]
  fun_induction resolveTildes env p with
  | case1 => simp [quotedPartOk] at ok
  | case2 _ _ _ _ ps ih =>
    rw [quotedPartOk, Bool.and_eq_true] at ok
    rw [parts ps ih ok.1]
  | case3 ps ih => rw [parts ps ih (by simpa only [quotedPartOk] using ok)]
  | case4 => simp [quotedPartOk] at ok
  | case5 => rfl

/-- Quoting the same parameter node preserves both bytes and failure
when the operand passes the static expander's double-quote check. -/
theorem hereStringBytes_quote_param (env : Env) (s t : Span)
    (xs ys : List WordPart) (e : Expansion (List WordPart))
    (ok : quotedPartOk (.parameter e) = true) :
    hereStringBytes env ⟨s, xs ++ .parameter e :: ys⟩ =
    hereStringBytes env ⟨t, xs ++ .doubleQuoted [.parameter e] :: ys⟩ := by
  have quoted (p : WordPart) (h : quotedPartOk p = true) :
      expandPart env (.doubleQuoted [p]) = expandPart env p := by
    rw [expandPart, whenQuotedOk, ite_eq_left (by simp [quotedPartsOk, h]),
      expandParts, expandParts_nil]
    cases expandPart env p <;> simp
  have prep (p : WordPart) (h : quotedPartOk p = true) :
      prepareHerePart env (.doubleQuoted [p]) = .doubleQuoted [prepareHerePart env p] := by
    simp only [prepareHerePart, quoted p h]
    cases expandPart env p <;> simp [resolveTildes]
  have go (p : WordPart) (h : quotedPartOk p = true) (ps qs : List WordPart) :
      expandParts env (ps ++ p :: qs) =
      expandParts env (ps ++ .doubleQuoted [p] :: qs) := by
    induction ps with
    | nil => simp only [List.nil_append, expandParts, quoted p h]
    | cons a ps ih => simp only [List.cons_append, expandParts, ih]
  have prepared : quotedPartOk (prepareHerePart env (.parameter e)) = true := by
    unfold prepareHerePart
    split <;> simp only [resolveTildes_eq env _ ok, ok]
  simp only [hereStringBytes, List.flatMap_append, List.flatMap_cons, hereStringPart,
    List.singleton_append, prep _ ok, go _ prepared]

/-- Plain scalar variables always pass the quote check. -/
theorem hereStringBytes_quote_bare (env : Env) (s t : Span)
    (xs ys : List WordPart) (name : String) :
    let p : WordPart := .parameter (.bare (.variable name.toUTF8 none))
    hereStringBytes env ⟨s, xs ++ p :: ys⟩ =
    hereStringBytes env ⟨t, xs ++ .doubleQuoted [p] :: ys⟩ :=
  hereStringBytes_quote_param env s t xs ys (.bare (.variable name.toUTF8 none)) rfl

theorem hereStringBytes_literal (env : Env) (s : String) :
    hereStringBytes env ⟨⟨0, 0⟩, [.literal s.toUTF8]⟩ =
      some (s.toUTF8.toList ++ [10]) := by
  apply hereStringBytes_of_static _ (by simp [isBracePart])
  exact staticWord?_literal env s.toUTF8

/-- An unquoted scalar contributes its entire value. A missing variable
contributes no bytes, so the final newline is still present. -/
theorem hereStringBytes_bare (env : Env) (name : String) (s : Span) :
    hereStringBytes env ⟨s, [.parameter (.bare (.variable name.toUTF8 none))]⟩ =
      some (((Env.lookup env name).getD "").toUTF8.toList ++ [10]) := by
  apply hereStringBytes_of_static _ (by simp [isBracePart])
  have decode : String.fromUTF8? name.toByteArray = some name := by
    rw [String.fromUTF8?, dite_eq_left name.isValidUTF8]
    rfl
  cases h : Env.lookup env name <;>
    simp [staticWord?, expandPartsList, expandPartList, expandPart, expandParam, decode, h]

theorem hereStringBytes_quotedParam (val : String) :
    hereStringBytes [("X", val)]
      ⟨⟨0, 0⟩,
        [.doubleQuoted [.parameter (.bare (.variable "X".toUTF8 none))]]⟩ =
      some (val.toUTF8.toList ++ [10]) := by
  have h := hereStringBytes_quote_bare [("X", val)] ⟨0, 0⟩ ⟨0, 0⟩ [] [] "X"
  simp only [List.nil_append] at h
  rw [← h, hereStringBytes_bare]
  simp [Env.lookup]

end BashLean.Semantics
