import BashLean.Parser.Parser
import BashLean.Semantics.WEnv

/-!
# Variable-name helpers

Name predicates shared by the static word expander and the
control-flow layer: what counts as a plain variable name, and the
name-list helpers behind `${!prefix*}`.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- The name of a bare variable parameter, if plain. -/
def varName? : Parameter (List WordPart) → Option String
  | .variable name none => String.fromUTF8? name
  | _ => none


/-- Look up a plain named variable, or `none` for other shapes. -/
def lookupVar (p : Parameter (List WordPart)) (ctx : WEnv) : Option (Option String) :=
  match varName? p with
  | some n => some (Env.lookup ctx.env n)
  | none => none

mutual
/-- The nonempty pieces of an operand after Bash removes its double quotes. -/
def unquotedPieces : WordPart → List WordPart
  | .doubleQuoted parts => unquotedPiecesList parts
  | .continuation => []
  | .literal b => if b.isEmpty then [] else [.literal b]
  | p => [p]

def unquotedPiecesList : List WordPart → List WordPart
  | [] => []
  | p :: ps => unquotedPieces p ++ unquotedPiecesList ps
end

/-- Does removing double quotes join a `$` or name with following text? -/
def joinsExpansion : List WordPart → Bool
  | .parameter (.bare (.variable name index)) :: .literal b :: ps =>
    b.toList.head?.any (fun c => c == 95 || (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) ||
      (97 ≤ c && c ≤ 122)) || joinsExpansion (.literal b :: ps)
  | .literal b :: p :: ps => b.toList.getLast? == some 36 || joinsExpansion (p :: ps)
  | _ :: ps => joinsExpansion ps
  | [] => false

mutual
/-- Is a part inside double quotes or a heredoc body expanded by the same rules
as outside? In `"${NAME-word}"`, Bash keeps single quotes in the operand, and
keeps a backslash unless it precedes `$`, `` ` ``, `"`, `\\` or `}`. The parts
do not record which quotes to keep, so such operands are rejected, even when the
operand is not selected. Tildes are not expanded there. -/
def quotedPartOk : WordPart → Bool
  | .escaped b => "$`\"\\}".toUTF8.toList.contains b
  | .singleQuoted _ | .ansiCQuoted _ | .localized _ | .tilde _ => false
  | .doubleQuoted parts => quotedPartsOk parts
  | .parameter (.braced _ _ (.defaulting _ _ operand)) =>
    quotedPartsOk operand && !joinsExpansion (unquotedPiecesList operand)
  | _ => true

def quotedPartsOk : List WordPart → Bool
  | [] => true
  | p :: ps => quotedPartOk p && quotedPartsOk ps
end

/-- Expand parts inside double quotes or a heredoc body. -/
def whenQuotedOk (parts : List WordPart) (bytes : Option (List UInt8)) :
    Option (List UInt8) :=
  if quotedPartsOk parts then bytes else none

/-- Is `s` a plain variable name? -/
def isVarName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun d => d.isAlpha || d.isDigit || d == '_')

/-- Character-list form of `hasNamePrefix`. -/
def hasNamePrefixList : List Char → List Char → Bool
  | [], _ => true
  | _, [] => false
  | p :: ps, c :: cs => (p == c) && hasNamePrefixList ps cs

/-- Does `name` begin with `prefix`, on character lists? -/
def hasNamePrefix (stem name : String) : Bool :=
  hasNamePrefixList stem.toList name.toList

/-- Deduplicate a name list, keeping the first occurrence. -/
def dedupNamesAux : List String → List String → List String
  | [], seen => seen
  | n :: ns, seen =>
    if n ∈ seen then dedupNamesAux ns seen
    else dedupNamesAux ns (n :: seen)

def dedupNames (l : List String) : List String := (dedupNamesAux l []).reverse

/-- The names in `env` beginning with `prefix`, once each, in order. -/
def matchingNames (ctx : WEnv) (stem : String) : List String :=
  dedupNames ((ctx.env.map Prod.fst).filter (hasNamePrefix stem))

end BashLean.Semantics
