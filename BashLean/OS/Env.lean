import BashLean.OS.Vfs

/-!
# Process environment, PATH lookup and startup hooks

`Env` is the ordered `environ` list.  `PATH` is split on `:` and searched
left to right for an executable regular file.  Startup hooks of `libc`/`ld.so`
and Bash are modeled by `hookDirty`, parameterized by a `Policy` of trusted
roots.
-/

namespace BashLean.OS

/-- Ordered process environment `NAME=value` pairs. -/
abbrev Env := List (String × String)

/-- Look up a variable (first occurrence wins). -/
def Env.lookup : Env → String → Option String
  | [], _ => none
  | (k, v) :: rest, n => if k = n then some v else Env.lookup rest n

/-- Set a variable in place, or append it when absent. -/
def Env.set : Env → String → String → Env
  | [], n, v => [(n, v)]
  | (k, v') :: rest, n, v =>
    if k = n then (k, v) :: rest else (k, v') :: Env.set rest n v

theorem Env.lookup_set_same (env : Env) (name val : String) :
    Env.lookup (Env.set env name val) name = some val := by
  induction env with
  | nil => simp [Env.set, Env.lookup]
  | cons kv rest ih =>
    rcases kv with ⟨k, v'⟩
    by_cases h : k = name
    · simp [Env.set, Env.lookup, h]
    · simp only [Env.set, Env.lookup, h, ↓reduceIte]
      exact ih

/-- Variables that select startup hooks of `libc`/`ld.so` or Bash. -/
def hookVars : List String :=
  ["LD_PRELOAD", "LD_AUDIT", "LD_LIBRARY_PATH", "GCONV_PATH", "LOCPATH",
   "TZDIR", "HOSTALIASES", "BASH_ENV", "ENV"]

/-- Policy of trusted locations and allowed `BASH_FUNC_*` exports. -/
structure Policy where
  trustedRoots : List String := []
  allowBashFunc : Bool := false
deriving DecidableEq, Repr

/-- Does `val` start with one of the trusted roots? -/
def underRoot (roots : List String) (val : String) : Bool :=
  roots.any fun r => val.startsWith r

/--
A variable is *dirty* when it selects a startup hook with a non-empty value that
is not under a trusted root, or when it is an exported `BASH_FUNC_*` and those
are not allowed.
-/
def hookDirty (p : Policy) (name val : String) : Bool :=
  (hookVars.contains name && val ≠ "" && !underRoot p.trustedRoots val) ||
  (name.startsWith "BASH_FUNC_" && val ≠ "" && !p.allowBashFunc)

/-- The list of dirty variable names of an environment. -/
def dirtyVars (p : Policy) (env : Env) : List String :=
  match env with
  | [] => []
  | kv :: rest =>
    if hookDirty p kv.1 kv.2 then kv.1 :: dirtyVars p rest else dirtyVars p rest

theorem mem_dirtyVars (p : Policy) : ∀ (env : Env) (kv : String × String),
    kv ∈ env → hookDirty p kv.1 kv.2 = true → kv.1 ∈ dirtyVars p env := by
  intro env
  induction env with
  | nil => intro kv hx _; simp at hx
  | cons head rest ih =>
    intro kv hx hd
    rcases List.mem_cons.mp hx with hxeq | hxt
    · have hh : hookDirty p head.1 head.2 = true := by rw [← hxeq]; exact hd
      have hname : kv.1 = head.1 := by rw [hxeq]
      rw [hname]
      simp [dirtyVars, hh]
    · have hih := ih kv hxt hd
      simp only [dirtyVars]
      by_cases h : hookDirty p head.1 head.2 = true
      · simp [h, hih]
      · simpa [h] using hih

theorem dirtyVars_nil_iff (p : Policy) : ∀ (env : Env),
    dirtyVars p env = [] ↔ ∀ kv ∈ env, hookDirty p kv.1 kv.2 = false := by
  intro env
  constructor
  · intro hnil kv hx
    cases hb : hookDirty p kv.1 kv.2
    · rfl
    · have hm := mem_dirtyVars p env kv hx hb
      rw [hnil] at hm
      simp at hm
  · intro hall
    induction env with
    | nil => simp [dirtyVars]
    | cons head rest ih =>
      have hhead : hookDirty p head.1 head.2 = false :=
        hall head (List.mem_cons.mpr (Or.inl rfl))
      have hrest : ∀ kv ∈ rest, hookDirty p kv.1 kv.2 = false := by
        intro kv hx
        exact hall kv (List.mem_cons.mpr (Or.inr hx))
      have hih := ih hrest
      simp [dirtyVars, hhead, hih]

/-- Split a string on a character, structurally on the character list. -/
def splitCharAux (c : Char) : List Char → List Char → List String
  | [], cur => [String.ofList cur.reverse]
  | x :: xs, cur =>
    if x = c then String.ofList cur.reverse :: splitCharAux c xs []
    else splitCharAux c xs (x :: cur)

/-- Split a string on every occurrence of `c` (empty fields kept). -/
def splitChar (c : Char) (s : String) : List String :=
  splitCharAux c s.toList []

/-- Split `PATH` on `:`. -/
def pathDirs (env : Env) : List String :=
  match Env.lookup env "PATH" with
  | some v => splitChar ':' v
  | none => []

/-- Normalized path components of an absolute path string. -/
def pathSegs (s : String) : List String :=
  (splitChar '/' s).filter (fun x => x ≠ "")

/-- Is `dir` a directory containing an executable `cmd`? -/
def World.hasExec (w : World) (dir cmd : String) : Bool :=
  let segs := pathSegs dir
  let p := segs ++ [cmd]
  match w.find? p with
  | some f => f.inode.kind == FileKind.file && f.inode.mode.ownerExec
  | none => false

/-- Resolve `cmd` through `PATH`: first directory winning. -/
def World.pathLookup (w : World) (env : Env) (cmd : String) :
    Option (String × FileObj) :=
  (pathDirs env).findSome? fun dir =>
    if w.hasExec dir cmd then
      let segs := pathSegs dir
      let p := segs ++ [cmd]
      match w.find? p with
      | some f => some (dir, f)
      | none => none
    else none

/-- Image identity of an external command. -/
abbrev ImageIdentity := String

/-- Summary of the externally observed effects of one image. -/
structure ExternalSemantics where
  events : List Event := []
deriving DecidableEq, Repr

/-- External-command contracts: image identity to an optional semantics.
Unknown images return `none` and admit arbitrary effects. -/
abbrev Contracts := ImageIdentity → Option ExternalSemantics

end BashLean.OS
