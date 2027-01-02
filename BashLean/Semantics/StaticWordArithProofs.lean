import BashLean.Semantics.StaticWordProofs

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Static word arithmetic proofs

Proofs for the `$(( ... ))` / `$[...]` arithmetic expansion in
`BashLean.Semantics.StaticWord`: delegation to `expandArithWord` and
the fail-closed rejections of dynamic, kept-quote, non-UTF-8 and
mutating bodies.
-/

namespace BashLean.Semantics

/-- A variable whose text parses as a literal evaluates to that
literal, wrapped to 64 bits, without changing the environment. -/
theorem evalArith_var_lit {fuel : Nat} {env : Env} {name text : String} {k : Int}
    (h : Env.lookup env name = some text) (hp : parseArith text = some (.lit k)) :
    evalArith (fuel + 2) env (.var name) = some (wrap64 k, env) := by
  simp [evalArith, lookupArith, evalVarText, h, hp, evalArith_lit]

/-- A literal body delegates to `parseArith` and `evalArithDefault`,
returning the wrapped value in decimal text. -/
theorem expandArithWord_lit {env : Env} {src : String} {n : Int}
    (hp : parseArith src = some (.lit n)) :
    expandArithWord env src = some (toString (wrap64 n), env) := by
  simp [expandArithWord, hp, evalArithDefault, evalArith_lit, isPureArith_lit]

/-- A bare variable whose text is a literal delegates the same way. -/
theorem expandArithWord_var_lit {env : Env} {src name text : String} {k : Int}
    (hp : parseArith src = some (.var name))
    (h : Env.lookup env name = some text)
    (hp2 : parseArith text = some (.lit k)) :
    expandArithWord env src = some (toString (wrap64 k), env) := by
  have hv : evalArith defaultFuel env (.var name) = some (wrap64 k, env) := by
    unfold defaultFuel
    exact evalArith_var_lit h hp2
  simp [expandArithWord, hp, evalArithDefault, hv, isPureArith_var]

/-- A pure expression whose evaluation leaves `Env` unchanged
expands to its decimal value. -/
theorem expandArithWord_pure {env : Env} {src : String} {e : Arith} {v : Int}
    (hp : parseArith src = some e) (h : isPureArith e = true)
    (hv : evalArithDefault env e = some (v, env)) :
    expandArithWord env src = some (toString v, env) := by
  simp [expandArithWord, hp, h, hv]

/-- A dynamic body rejects before any arithmetic is attempted. -/
theorem expandArith_none_of_expandParts_none {env : Env} {parts : List WordPart}
    (h : expandParts env parts = none) : expandArith env parts = none := by
  simp [expandArith, whenQuotedOk, h]

/-- A body with a quote that Bash keeps in the source rejects. -/
theorem expandArith_none_of_kept_quote {env : Env} {parts : List WordPart}
    (h : quotedPartsOk parts = false) : expandArith env parts = none := by
  simp [expandArith, whenQuotedOk, h]

/-- A body whose expansion is not valid UTF-8 rejects. -/
theorem expandArith_none_of_not_utf8 {env : Env} {parts : List WordPart}
    {bs : List UInt8} (h : expandParts env parts = some bs)
    (hdec : String.fromUTF8? bs.toByteArray = none) :
    expandArith env parts = none := by
  by_cases hq : quotedPartsOk parts <;> simp [expandArith, whenQuotedOk, hq, h, hdec]

/-- A mutating body rejects, even when its value would be determined. -/
theorem expandArith_none_of_impure {env : Env} {parts : List WordPart}
    {bs : List UInt8} {src : String} {e : Arith}
    (h : expandParts env parts = some bs)
    (hdec : String.fromUTF8? bs.toByteArray = some src)
    (hp : parseArith src = some e) (himp : isPureArith e = false) :
    expandArith env parts = none := by
  by_cases hq : quotedPartsOk parts <;>
    simp [expandArith, whenQuotedOk, hq, h, hdec, expandArithWord_impure_none hp himp]

end BashLean.Semantics
