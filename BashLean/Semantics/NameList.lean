import BashLean.OS.Env

/-!
# Prefix name lists

The `${!prefix*}` / `${!prefix@}` name list: environment names with a
given prefix, deduplicated, ordered bytewise by UTF-8 bytes as Bash 5.2
orders them. The separator for `*` lives with the expansion in
`BashLean.Semantics.StaticWord`.
-/

namespace BashLean.Semantics

open BashLean.OS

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

/-- Bytewise `≤` on byte lists: lexicographic on `UInt8`, with a proper
prefix smaller than its extension. This is the order Bash 5.2 uses for
`${!prefix*}` and `${!prefix@}` name lists. -/
def byteLe : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | b :: bs, c :: cs => (b.toNat < c.toNat) || (b.toNat == c.toNat && byteLe bs cs)

/-- Bytewise `≤` on variable names, through their UTF-8 bytes. -/
def nameLe (a b : String) : Bool := byteLe a.toUTF8.toList b.toUTF8.toList

/-- The names in `env` beginning with `prefix`, once each, in bytewise
order of their UTF-8 bytes, as Bash 5.2 orders `${!prefix*}` and
`${!prefix@}`. -/
def matchingNames (env : Env) (stem : String) : List String :=
  List.mergeSort (dedupNames ((env.map Prod.fst).filter (hasNamePrefix stem))) nameLe

end BashLean.Semantics
