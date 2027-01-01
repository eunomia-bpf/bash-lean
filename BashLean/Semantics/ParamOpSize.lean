import BashLean.Syntax.Ast

/-!
# `ParamOp` sizes

`sizeOf` on a constructed `ParamOp`: one plus the sizes of its fields.
Kept in its own module so `BashLean.Semantics.StaticWord` stays under the
per-file line cap; the termination arguments of `expandIndirectBraced`
and `expandBraced` rewrite with these.
-/

namespace BashLean.Semantics

open BashLean.Syntax

theorem sizeOf_paramOp_defaulting (op : DefaultOp) (testNull : Bool)
    (operand : List WordPart) :
    sizeOf (ParamOp.defaulting op testNull operand) =
      1 + sizeOf op + sizeOf testNull + sizeOf operand := rfl

theorem sizeOf_paramOp_remove (side : Side) (longest : Bool)
    (pattern : List WordPart) :
    sizeOf (ParamOp.remove side longest pattern) =
      1 + sizeOf side + sizeOf longest + sizeOf pattern := rfl

theorem sizeOf_paramOp_replace (mode : ReplaceMode) (pattern : List WordPart)
    (replacement : Option (List WordPart)) :
    sizeOf (ParamOp.replace mode pattern replacement) =
      1 + sizeOf mode + sizeOf pattern + sizeOf replacement := rfl

theorem sizeOf_paramOp_changeCase (upper all : Bool)
    (pattern : Option (List WordPart)) :
    sizeOf (ParamOp.changeCase upper all pattern) =
      1 + sizeOf upper + sizeOf all + sizeOf pattern := rfl

theorem sizeOf_paramOp_toggleCase (all : Bool) (pattern : Option (List WordPart)) :
    sizeOf (ParamOp.toggleCase all pattern) =
      1 + sizeOf all + sizeOf pattern := rfl

end BashLean.Semantics
