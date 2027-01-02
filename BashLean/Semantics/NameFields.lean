import BashLean.Semantics.StaticWord

/-!
# Quoted `${!prefix@}` field boundaries

The field-preserving layer above `BashLean.Semantics.StaticWord`: a
quoted `${!prefix@}` yields one field per matching name, so zero
matches yield no fields and two matches yield two, while a quoted
`${!prefix*}` still yields a single joined field. The single-word
expansion in `StaticWord` is unchanged and still joins `@` with a
space, which is what scalar contexts (assignments, conditions,
redirection targets) see in Bash 5.2. This layer is used only where
field boundaries matter: command arguments and explicit `for` lists.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- The fields of a quoted `${!prefix@}`: one field per matching
name, in `matchingNames` order. Empty or invalid prefixes reject;
no matches yield no fields. Quoted `${!prefix*}` is a single
joined field, like the unquoted form, so only `.at` has fields. -/
def expandNamesFields (env : Env) (stem : ByteArray) (mode : AllElements) :
    Option (List (List UInt8)) :=
  match String.fromUTF8? stem with
  | some stemStr =>
    if stemStr.isEmpty || !isVarName stemStr then none
    else match mode with
      | .star => some [List.intercalate (starSeparator env)
          ((matchingNames env stemStr).map (fun n => n.toUTF8.toList))]
      | .at => some ((matchingNames env stemStr).map (fun n => n.toUTF8.toList))
  | none => none


/-- Whether a part can produce several fields. Only a quoted
`${!prefix@}` does: inside double quotes each match is its own
field, while every other part contributes a single field. -/
def partMultiField (p : WordPart) : Bool :=
  match p with
  | .doubleQuoted inner => inner.any fun q =>
      match q with
      | .parameter (.names _ .at) => true
      | _ => false
  | _ => false

/-- Whether a word can produce several fields. -/
def wordMultiField : Word → Bool
  | ⟨_, parts⟩ => parts.any partMultiField

/-- Combine per-part field results into the fields of the whole.
A part producing no fields (a quoted `${!prefix@}` with no
matches) is skipped: surrounding parts still form their field.
Only when every part produces no fields does the whole produce
no fields. Any dynamic part rejects. An empty part list is one
empty field. -/
def combineFields : List (Option (List (List UInt8))) → Option (List (List UInt8))
  | [] => some [[]]
  | [x] => x
  | x :: xs =>
    match x, combineFields xs with
    | some [], some [] => some []
    | some [], some ys => some ys
    | some xs, some [] => some xs
    | some xs, some ys => some (xs.flatMap fun a => ys.map fun b => a ++ b)
    | _, _ => none

/-- Expand one part inside double quotes to its fields, preserving
field boundaries: a quoted `${!prefix@}` yields one field per
match, a quoted `${!prefix*}` one joined field, and any other
part a single field. Quoted-context validity is checked by the
caller through `quotedPartsOk`. -/
def expandQuotedPartFields (env : Env) : WordPart → Option (List (List UInt8))
  | .parameter (.names stem mode) => expandNamesFields env stem mode
  | p =>
    match expandPart env p with
    | none => none
    | some bs => some [bs]

/-- Expand parts inside double quotes to their fields, distributing
a multi-field part over the surrounding fields by cartesian
product. -/
def expandQuotedPartsFields (env : Env) (parts : List WordPart) :
    Option (List (List UInt8)) :=
  combineFields (parts.map (expandQuotedPartFields env))

/-- Expand a double-quoted part to its fields. Fails closed when
the quoted parts are not acceptable in a double-quoted context. -/
def expandDoubleQuotedFields (env : Env) (parts : List WordPart) :
    Option (List (List UInt8)) :=
  if quotedPartsOk parts then expandQuotedPartsFields env parts else none

/-- Expand one part to its fields. A double-quoted part expands
through the field-preserving quoted layer, which keeps each
`${!prefix@}` match in its own field; every other part expands
through the single-word expander. -/
def expandPartFields (env : Env) : WordPart → Option (List (List UInt8))
  | .doubleQuoted parts => expandDoubleQuotedFields env parts
  | .localized parts => expandDoubleQuotedFields env parts
  | p =>
    match expandPart env p with
    | none => none
    | some bs => some [bs]

/-- Expand a word to its fields, preserving field boundaries.
Parts expand left to right and combine by cartesian product,
like `expandPartsWords` for brace parts. A word whose parts all
produce no fields expands to no fields; a word containing a
brace part is outside this layer and rejects, since brace
expansion already produced its own field list through
`staticWords?`. -/
def expandWordFields (env : Env) (parts : List WordPart) :
    Option (List (List UInt8)) :=
  combineFields (parts.map (expandPartFields env))

/-- Expand a word to its field strings, or `none` if dynamic or
if the word contains a brace part. A word whose quoted
`${!prefix@}` parts all have no matches expands to no fields. -/
def staticFields? (env : Env) (w : Word) : Option (List String) :=
  match expandWordFields env w.parts with
  | some fields => fields.foldr (fun bs acc =>
      match String.fromUTF8? (List.toByteArray bs), acc with
      | some s, some rest => some (s :: rest)
      | _, _ => none) (some [])
  | none => none

end BashLean.Semantics
