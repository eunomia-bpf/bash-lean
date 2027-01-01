import BashLean.Semantics.StaticWord

/-!
# Heredoc and here-string bodies

The byte content of a heredoc or here-string, in the statically
determined fragment: literal bodies are their own bytes, and expandable
bodies use the same generic word expansion as every other statically
determined word (`BashLean.Semantics.StaticWord`). Anything dynamic —
command or process substitution, arithmetic, globs, defaults, pattern
removal — is rejected with `none` rather than approximated. Tab
stripping for `<<-` has already happened in the parser, which discards
leading tabs from each body line, so no stripping is repeated here.

A here-string operand is expanded and a trailing newline is appended,
as in Bash. An unquoted parameter is rejected: its expansion is split
on `IFS` and the pieces joined with single spaces before the newline,
and `IFS` is not part of `Env`, so only quoted parameters have a known
result.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS

/-- The bytes a heredoc body delivers to its input descriptor. -/
def hereBodyBytes (env : Env) (doc : HereDoc) : Option (List UInt8) :=
  match doc.body with
  | .literal b => some b.toList
  | .expandable parts => whenQuotedOk parts (expandParts env parts)

/-- A parameter outside quotes, whose expansion `IFS` splitting may
change. -/
def unquotedParamPart : WordPart → Bool
  | .parameter _ => true
  | _ => false

/-- The bytes a here-string operand delivers: the statically determined
expansion plus a trailing newline. -/
def hereStringBytes (env : Env) (w : Word) : Option (List UInt8) :=
  if w.parts.any unquotedParamPart then none
  else (expandParts env w.parts).map (· ++ [10])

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

theorem hereStringBytes_literal (env : Env) (s : String) :
    hereStringBytes env ⟨⟨0, 0⟩, [.literal s.toUTF8]⟩ =
      some (s.toUTF8.toList ++ [10]) := by
  simp [hereStringBytes, expandParts, expandPart, unquotedParamPart]

/-- An unquoted parameter in a here-string has no statically known
bytes. -/
theorem hereStringBytes_unquotedParam_none (env : Env) :
    hereStringBytes env
      ⟨⟨0, 0⟩, [.parameter (.bare (.variable "X".toUTF8 none))]⟩ = none := rfl

theorem hereStringBytes_quotedParam (val : String) :
    hereStringBytes [("X", val)]
      ⟨⟨0, 0⟩,
        [.doubleQuoted [.parameter (.bare (.variable "X".toUTF8 none))]]⟩ =
      some (val.toUTF8.toList ++ [10]) := by
  have hX : String.fromUTF8? "X".toByteArray = some "X" := by decide
  simp [hereStringBytes, expandParts, expandPart, expandParam, Env.lookup, hX,
    unquotedParamPart, whenQuotedOk, quotedPartsOk, quotedPartOk]

end BashLean.Semantics
