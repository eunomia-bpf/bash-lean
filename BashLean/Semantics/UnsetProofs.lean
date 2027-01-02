import BashLean.Semantics.Unset

namespace BashLean.Semantics

open BashLean.OS

/-- A valid name has a head character that is a letter or `_`,
and every later character is a letter, digit or `_`. -/
theorem isVarName_head {s : String} (h : isVarName s = true) :
    ∃ c cs, s.toList = c :: cs ∧ (c.isAlpha || c == '_') = true ∧
      cs.all (fun d => d.isAlpha || d.isDigit || d == '_') = true := by
  cases hlist : s.toList with
  | nil => simp [isVarName, hlist] at h
  | cons c cs =>
      simp only [isVarName, hlist, Bool.and_eq_true] at h
      obtain ⟨hc, hcs⟩ := h
      exact ⟨c, cs, rfl, hc, hcs⟩

/-- The head character of a valid name is not `-`. -/
theorem isVarName_head_ne_dash {s : String} (h : isVarName s = true)
    {c : Char} {cs : List Char} (hlist : s.toList = c :: cs) : c ≠ '-' := by
  obtain ⟨c0, cs0, h0, hc, -⟩ := isVarName_head h
  rw [hlist] at h0
  rw [List.cons.injEq] at h0
  obtain ⟨rfl, -⟩ := h0
  intro hdash
  subst hdash
  simp at hc

/-- A valid name is never `--`. -/
theorem isVarName_ne_doubleDash {s : String} (h : isVarName s = true) :
    s ≠ "--" := by
  intro he
  obtain ⟨c, cs, hlist, hc, -⟩ := isVarName_head h
  have hdd : ("--" : String).toList = '-' :: '-' :: [] := rfl
  rw [he, hdd] at hlist
  rw [List.cons.injEq] at hlist
  obtain ⟨rfl, -⟩ := hlist
  simp at hc

/-- The flag triples of the single-letter option words. -/
theorem unsetOptionFlags_v : unsetOptionFlags "-v" = (true, false, false) := rfl
theorem unsetOptionFlags_n : unsetOptionFlags "-n" = (false, false, true) := rfl
theorem unsetOptionFlags_f : unsetOptionFlags "-f" = (false, true, false) := rfl
theorem unsetOptionFlags_nv : unsetOptionFlags "-nv" = (true, false, true) := rfl

/-- A valid name is never an option word. -/
theorem unsetOptionWord_of_isVarName {s : String} (h : isVarName s = true) :
    unsetOptionWord s = false := by
  obtain ⟨c, cs, hlist, -, -⟩ := isVarName_head h
  simp [unsetOptionWord, hlist, isVarName_head_ne_dash h hlist]

/-- A valid name is never dash-shaped. -/
theorem dashShape_of_isVarName {s : String} (h : isVarName s = true) :
    (s.toList.head? == some '-' && s.length ≥ 2) = false := by
  obtain ⟨c, cs, hlist, -, -⟩ := isVarName_head h
  simp [hlist, isVarName_head_ne_dash h hlist]

/-- A word that is not `--`, not an option word and not
dash-shaped is a name: the scan stops at it and returns it as
the first name, with the flags unchanged. -/
theorem scanUnsetArgs_cons_name (a : String) (rest : List String)
    (v f n : Bool)
    (hne : a ≠ "--") (hopt : unsetOptionWord a = false)
    (hdash : (a.toList.head? == some '-' && a.length ≥ 2) = false) :
    scanUnsetArgs (a :: rest) v f n = .ok v f n (a :: rest) := by
  simp [scanUnsetArgs, hne, hopt, hdash]

/-- An option word folds its flags into the accumulated ones
and the scan continues with the rest. -/
theorem scanUnsetArgs_cons_option (a : String) (rest : List String)
    (v f n : Bool)
    (hne : a ≠ "--") (hopt : unsetOptionWord a = true) :
    scanUnsetArgs (a :: rest) v f n =
      scanUnsetArgs rest (v || (unsetOptionFlags a).1)
        (f || (unsetOptionFlags a).2.1) (n || (unsetOptionFlags a).2.2) := by
  simp [scanUnsetArgs, hne, hopt]

/-- An empty argument list deletes nothing and succeeds. -/
theorem evalUnsetArgs_nil (env : Env) :
    evalUnsetArgs env [] = (0, env) := rfl

/-- A single valid name is deleted from the environment. -/
theorem evalUnsetArgs_single_valid {env : Env} {name : String}
    (h : isVarName name = true) :
    evalUnsetArgs env [name] = (0, Env.delete env name) := by
  have hs := scanUnsetArgs_cons_name name [] false false false
    (isVarName_ne_doubleDash h) (unsetOptionWord_of_isVarName h)
    (dashShape_of_isVarName h)
  simp [evalUnsetArgs, hs, unsetNames, h]

/-- An invalid name is ignored in the default mode: the status
stays `0` and the environment is unchanged. The name must not
be option-shaped or dash-shaped, since those are scanned as
options or usage errors instead. -/
theorem evalUnsetArgs_single_invalid_default {env : Env} {name : String}
    (h : isVarName name = false) (hne : name ≠ "--")
    (hopt : unsetOptionWord name = false)
    (hdash : (name.toList.head? == some '-' && name.length ≥ 2) = false) :
    evalUnsetArgs env [name] = (0, env) := by
  have hs := scanUnsetArgs_cons_name name [] false false false hne hopt hdash
  simp [evalUnsetArgs, hs, unsetNames, h]

/-- An invalid name under `-v` reports `1` and leaves the
environment unchanged. -/
theorem evalUnsetArgs_single_invalid_v {env : Env} {name : String}
    (h : isVarName name = false) (hne : name ≠ "--")
    (hopt : unsetOptionWord name = false)
    (hdash : (name.toList.head? == some '-' && name.length ≥ 2) = false) :
    evalUnsetArgs env ["-v", name] = (1, env) := by
  have h1 := scanUnsetArgs_cons_option "-v" [name] false false false
    (by decide) (by decide)
  have hs := scanUnsetArgs_cons_name name [] true false false hne hopt hdash
  simp [evalUnsetArgs, h1, hs, unsetOptionFlags_v, unsetNames, h]

/-- A valid name under `-v` is deleted and succeeds. -/
theorem evalUnsetArgs_single_valid_v {env : Env} {name : String}
    (h : isVarName name = true) :
    evalUnsetArgs env ["-v", name] = (0, Env.delete env name) := by
  have h1 := scanUnsetArgs_cons_option "-v" [name] false false false
    (by decide) (by decide)
  have hs := scanUnsetArgs_cons_name name [] true false false
    (isVarName_ne_doubleDash h) (unsetOptionWord_of_isVarName h)
    (dashShape_of_isVarName h)
  simp [evalUnsetArgs, h1, hs, unsetOptionFlags_v, unsetNames, h]

/-- A bad option cluster is a usage error: status `2`, and no
name is processed, even a valid one that follows it. -/
theorem evalUnsetArgs_badCluster {env : Env} {name : String} :
    evalUnsetArgs env ["-x", name] = (2, env) := by
  have hl : 2 ≤ ("-x" : String).length := by decide
  simp [evalUnsetArgs, scanUnsetArgs, unsetOptionWord, hl]

/-- A bad cluster anywhere before the first name is still a
usage error, with nothing processed. -/
theorem evalUnsetArgs_badCluster_after_valid_option {env : Env} {name : String} :
    evalUnsetArgs env ["-v", "-q", name] = (2, env) := by
  have hl : 2 ≤ ("-q" : String).length := by decide
  simp [evalUnsetArgs, scanUnsetArgs, unsetOptionWord, hl]

/-- `-v` together with `-f` reports `1` and processes no name,
whether the flags arrive as separate words or one cluster. -/
theorem evalUnsetArgs_v_and_f {env : Env} {name : String}
    (h : isVarName name = true) :
    evalUnsetArgs env ["-v", "-f", name] = (1, env) ∧
    evalUnsetArgs env ["-vf", name] = (1, env) := by
  have hs := scanUnsetArgs_cons_name name [] true true false
    (isVarName_ne_doubleDash h) (unsetOptionWord_of_isVarName h)
    (dashShape_of_isVarName h)
  have h1 := scanUnsetArgs_cons_option "-v" ["-f", name] false false false
    (by decide) (by decide)
  have h2 := scanUnsetArgs_cons_option "-f" [name] true false false
    (by decide) (by decide)
  have h3 := scanUnsetArgs_cons_option "-vf" [name] false false false
    (by decide) (by decide)
  have hvf : unsetOptionFlags "-vf" = (true, true, false) := rfl
  simp [evalUnsetArgs, h1, h2, hs, h3, hvf, unsetOptionFlags_v, unsetOptionFlags_f]

/-- `-n` suppresses deletion: a valid name is kept and the
status stays `0`. -/
theorem evalUnsetArgs_n_keeps {env : Env} {name : String}
    (h : isVarName name = true) :
    evalUnsetArgs env ["-n", name] = (0, env) := by
  have h1 := scanUnsetArgs_cons_option "-n" [name] false false false
    (by decide) (by decide)
  have hs := scanUnsetArgs_cons_name name [] false false true
    (isVarName_ne_doubleDash h) (unsetOptionWord_of_isVarName h)
    (dashShape_of_isVarName h)
  simp [evalUnsetArgs, h1, hs, unsetOptionFlags_n, unsetNames, h]

/-- `-f` leaves variables untouched, as there is no function
table in this layer. -/
theorem evalUnsetArgs_f_keeps {env : Env} {name : String}
    (h : isVarName name = true) :
    evalUnsetArgs env ["-f", name] = (0, env) := by
  have h1 := scanUnsetArgs_cons_option "-f" [name] false false false
    (by decide) (by decide)
  have hs := scanUnsetArgs_cons_name name [] false true false
    (isVarName_ne_doubleDash h) (unsetOptionWord_of_isVarName h)
    (dashShape_of_isVarName h)
  simp [evalUnsetArgs, h1, hs, unsetOptionFlags_f, unsetNames, h]

/-- `-n` with `-v` still checks names: an invalid name reports
`1` while nothing is deleted. -/
theorem evalUnsetArgs_nv_invalid {env : Env} {name : String}
    (h : isVarName name = false) (hne : name ≠ "--")
    (hopt : unsetOptionWord name = false)
    (hdash : (name.toList.head? == some '-' && name.length ≥ 2) = false) :
    evalUnsetArgs env ["-nv", name] = (1, env) := by
  have h1 := scanUnsetArgs_cons_option "-nv" [name] false false false
    (by decide) (by decide)
  have hs := scanUnsetArgs_cons_name name [] true false true hne hopt hdash
  simp [evalUnsetArgs, h1, hs, unsetOptionFlags_nv, unsetNames, h]

/-- `--` ends option scanning and is consumed: the name that
follows it is processed as a name. -/
theorem evalUnsetArgs_doubleDash {env : Env} {name : String}
    (h : isVarName name = true) :
    evalUnsetArgs env ["--", name] = (0, Env.delete env name) := by
  have h1 : scanUnsetArgs ("--" :: [name]) false false false =
      .ok false false false [name] := rfl
  have hs := scanUnsetArgs_cons_name name [] false false false
    (isVarName_ne_doubleDash h) (unsetOptionWord_of_isVarName h)
    (dashShape_of_isVarName h)
  simp [evalUnsetArgs, h1, hs, unsetNames, h]

/-- After the first name, a dash word is a name, not an option:
`-v` following a valid name is an invalid name, which the
default mode ignores, so the status stays `0` and only the
first name is deleted. -/
theorem evalUnsetArgs_option_shaped_name {env : Env} {name : String}
    (h : isVarName name = true) :
    evalUnsetArgs env [name, "-v"] = (0, Env.delete env name) := by
  have hs := scanUnsetArgs_cons_name name ["-v"] false false false
    (isVarName_ne_doubleDash h) (unsetOptionWord_of_isVarName h)
    (dashShape_of_isVarName h)
  simp [evalUnsetArgs, hs, unsetNames, h, show isVarName "-v" = false from rfl]

/-- A lone `-` is a name, not an option. -/
theorem evalUnsetArgs_lone_dash {env : Env} :
    evalUnsetArgs env ["-"] = (0, env) := by
  have hs := scanUnsetArgs_cons_name "-" [] false false false
    (by decide) (by decide) (by decide)
  simp [evalUnsetArgs, hs, unsetNames, isVarName]

/-- Deleting several valid names processes each of them, in
order, and succeeds. -/
theorem evalUnsetArgs_many_valid {env : Env} {a b : String}
    (ha : isVarName a = true) (hb : isVarName b = true) :
    evalUnsetArgs env [a, b] = (0, Env.delete (Env.delete env a) b) := by
  have hs := scanUnsetArgs_cons_name a [b] false false false
    (isVarName_ne_doubleDash ha) (unsetOptionWord_of_isVarName ha)
    (dashShape_of_isVarName ha)
  have hs2 := scanUnsetArgs_cons_name b [] false false false
    (isVarName_ne_doubleDash hb) (unsetOptionWord_of_isVarName hb)
    (dashShape_of_isVarName hb)
  simp [evalUnsetArgs, hs, hs2, unsetNames, ha, hb]

/-- Under `-v`, an invalid name between valid ones sets the
status to `1` but the valid names around it are still deleted. -/
theorem evalUnsetArgs_v_invalid_between {env : Env} {a bad b : String}
    (ha : isVarName a = true) (hb : isVarName b = true)
    (hbad : isVarName bad = false) (hne : bad ≠ "--")
    (hopt : unsetOptionWord bad = false)
    (hdash : (bad.toList.head? == some '-' && bad.length ≥ 2) = false) :
    evalUnsetArgs env ["-v", a, bad, b] =
      (1, Env.delete (Env.delete env a) b) := by
  have h1 := scanUnsetArgs_cons_option "-v" [a, bad, b] false false false
    (by decide) (by decide)
  have hs := scanUnsetArgs_cons_name a [bad, b] true false false
    (isVarName_ne_doubleDash ha) (unsetOptionWord_of_isVarName ha)
    (dashShape_of_isVarName ha)
  have hs2 := scanUnsetArgs_cons_name bad [b] true false false hne hopt hdash
  have hs3 := scanUnsetArgs_cons_name b [] true false false
    (isVarName_ne_doubleDash hb) (unsetOptionWord_of_isVarName hb)
    (dashShape_of_isVarName hb)
  simp [evalUnsetArgs, h1, hs, hs2, hs3, unsetOptionFlags_v, unsetNames, ha, hb,
    hbad]

/-- An option cluster folds its flags: `-vn` behaves as `-v`
with `-n`. -/
theorem scanUnsetArgs_cluster {rest : List String} :
    scanUnsetArgs ("-vn" :: rest) false false false =
      scanUnsetArgs rest true false true := rfl

end BashLean.Semantics
