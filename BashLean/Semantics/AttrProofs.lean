import BashLean.Semantics.VarAttrs
import BashLean.Semantics.StaticWord
import BashLean.Semantics.Builtins

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- An exported variable's `@A` is the `declare -x` declaration,
quoting the value with the shared `@Q` quoting. -/
theorem expandAttrTransform_assignment_exported {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) (ha : VarAttrs.lookup [(n, [VarAttr.export])] n = some [VarAttr.export]) :
    expandAttrTransform [(n, [VarAttr.export])] env n .assignment =
      some (attrDecl n [VarAttr.export] v) := by
  simp [expandAttrTransform, hv, ha, attrDecl, scalarAttrOk, attrIsExport]

/-- A recorded local variable's `@A` is the plain declaration. -/
theorem expandAttrTransform_assignment_local {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) :
    expandAttrTransform [] env n .assignment = some (attrDecl n [] v) := by
  simp [expandAttrTransform, hv, VarAttrs.lookup, attrDecl, scalarAttrOk, attrIsExport]

/-- An exported variable's `@a` is `x`. -/
theorem expandAttrTransform_attributes_exported {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) :
    expandAttrTransform [(n, [VarAttr.export])] env n .attributes = some [120] := by
  simp [expandAttrTransform, hv, VarAttrs.lookup, attrLetters]

/-- A local variable's `@a` is empty. -/
theorem expandAttrTransform_attributes_local {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) :
    expandAttrTransform [] env n .attributes = some [] := by
  simp [expandAttrTransform, hv, VarAttrs.lookup]

/-- An unset variable expands to empty under both attribute
transforms, even when its export flag is recorded. -/
theorem expandAttrTransform_unset {attrs : VarAttrs} {n : String} {t : Transform}
    (h : Env.lookup ([] : Env) n = none) :
    expandAttrTransform attrs [] n t = some [] := by
  simp [expandAttrTransform, h]

/-- A non-scalar flag set rejects `@A` and `@a` rather than claiming
a scalar declaration. -/
theorem expandAttrTransform_nonScalar {env : Env} {n v : String} {t : Transform}
    (hv : Env.lookup env n = some v) (ht : t = .assignment ∨ t = .attributes) :
    expandAttrTransform [(n, [VarAttr.integer])] env n t = none := by
  rcases ht with rfl | rfl <;> simp [expandAttrTransform, hv, VarAttrs.lookup, attrDecl, attrLetters, scalarAttrOk, attrIsExport]

/-- `exportedEnv` keeps only the exported bindings, in order. -/
theorem exportedEnv_exported {env : Env} {n v : String}
    (hv : env = [(n, v)]) :
    exportedEnv [(n, [VarAttr.export])] env = [(n, v)] := by
  simp [exportedEnv, hv, VarAttrs.lookup, attrIsExport]

/-- `exportedEnv` drops local bindings. -/
theorem exportedEnv_local {env : Env} {n v : String}
    (hv : env = [(n, v)]) :
    exportedEnv [] env = [] := by
  simp [exportedEnv, hv, VarAttrs.lookup, attrIsExport]

/-- `exportedEnv` drops a local binding but keeps an exported one. -/
theorem exportedEnv_mixed {n v w : String} (h : n ≠ w) :
    exportedEnv [(n, [VarAttr.export])] [(n, v), (w, "x")] = [(n, v)] := by
  simp [exportedEnv, VarAttrs.lookup, attrIsExport, h]

/-- Recording an export flag then projecting it back returns the
binding; the value binding is unchanged. -/
theorem exportedEnv_after_set {n v : String} :
    exportedEnv (VarAttrs.set [] n [VarAttr.export]) [(n, v)] = [(n, v)] := by
  simp [exportedEnv, VarAttrs.lookup, VarAttrs.set, attrIsExport]

end BashLean.Semantics
