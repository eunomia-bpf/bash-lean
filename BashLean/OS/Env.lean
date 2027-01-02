import BashLean.OS.Vfs

/-!
# Process environment, PATH lookup and startup hooks

`Env` is the ordered `environ` list.  `PATH` is split on `:` and searched
left to right for an executable regular file.  Startup hooks of `libc`/`ld.so`
and Bash are modeled by `hookDirty`, parameterized by a `Policy` of trusted
roots.
-/

namespace BashLean.OS

/-- Look up a variable (first occurrence wins). -/
def Env.lookup : Env → String → Option String
  | [], _ => none
  | (k, v) :: rest, n => if k = n then some v else Env.lookup rest n

/-- Set a variable in place, or append it when absent. -/
def Env.set : Env → String → String → Env
  | [], n, v => [(n, v)]
  | (k, v') :: rest, n, v =>
    if k = n then (k, v) :: rest else (k, v') :: Env.set rest n v

/-- Remove every binding of a variable, preserving the order of the
rest. -/
def Env.delete : Env → String → Env
  | [], _ => []
  | (k, v) :: rest, n => if k = n then Env.delete rest n else (k, v) :: Env.delete rest n

theorem Env.lookup_delete_self (env : Env) (name : String) :
    Env.lookup (Env.delete env name) name = none := by
  induction env with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v'⟩
    by_cases h : k = name
    · simp [Env.delete, Env.lookup, h, ih]
    · simp only [Env.delete, Env.lookup, h, ↓reduceIte]
      exact ih

theorem Env.lookup_delete_other {env : Env} {name other : String}
    (h : name ≠ other) :
    Env.lookup (Env.delete env other) name = Env.lookup env name := by
  induction env with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v'⟩
    by_cases hk : k = other
    · simp only [Env.delete, Env.lookup, hk, ↓reduceIte]
      by_cases hn : k = name
      · rw [hn] at hk; exact absurd hk h
      · have hkname : other ≠ name := by
          rintro rfl; exact hn hk
        simp only [hkname, ↓reduceIte]; exact ih
    · simp only [Env.delete, Env.lookup, hk, ↓reduceIte]
      by_cases hn : k = name
      · simp only [hn, ↓reduceIte]
      · simp only [Env.lookup, hn, ↓reduceIte]; exact ih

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

/-- Split a string on a character, structurally on the character list. -/
def splitCharAux (c : Char) : List Char → List Char → List String
  | [], cur => [String.ofList cur.reverse]
  | x :: xs, cur =>
    if x = c then String.ofList cur.reverse :: splitCharAux c xs []
    else splitCharAux c xs (x :: cur)

/-- Split a string on every occurrence of `c` (empty fields kept). -/
def splitChar (c : Char) (s : String) : List String :=
  splitCharAux c s.toList []

/-- Split on either of two separators (empty fields kept). -/
def splitChars (c d : Char) (s : String) : List String :=
  (splitChar c s).flatMap (splitChar d)

/-- Components of a path. Repeated slashes and `.` do not change the path.
A `..` is kept because removing it lexically is wrong across symlinks. -/
def rootSegs (s : String) : List String :=
  (splitChar '/' s).filter fun x => x ≠ "" && x ≠ "."

def isAbsolute (s : String) : Bool := s.toList.head? == some '/'

/-- Is `val` an absolute path at or below a trusted root? Roots match whole
components and a path containing `..` is never trusted. -/
def underRoot (roots : List String) (val : String) : Bool :=
  isAbsolute val && !(rootSegs val).contains ".." &&
    roots.any fun r => isAbsolute r && isPrefixOf (rootSegs r) (rootSegs val)

/-- A trusted path extends some root by whole components, none of them `..`. -/
theorem underRoot_sound {roots : List String} {val : String}
    (h : underRoot roots val = true) :
    isAbsolute val = true ∧ ".." ∉ rootSegs val ∧
      ∃ r ∈ roots, isAbsolute r = true ∧ ∃ rest, rootSegs val = rootSegs r ++ rest := by
  simp only [underRoot, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at h
  obtain ⟨⟨habs, hdots⟩, r, hr, hrabs, hpre⟩ := h
  exact ⟨habs, by simpa using hdots, r, hr, hrabs, _, (isPrefixOf_drop _ _ hpre).symm⟩

/-- The paths named by a hook variable. The loader splits `LD_PRELOAD` on
colons and spaces and skips empty fields. `LD_LIBRARY_PATH` also accepts
semicolons. An empty field of a search list is the current directory. -/
def hookPaths (name val : String) : List String :=
  if name = "LD_PRELOAD" then (splitChars ':' ' ' val).filter (· ≠ "")
  else if name = "LD_LIBRARY_PATH" then splitChars ':' ';' val
  else if ["LD_AUDIT", "GCONV_PATH", "LOCPATH"].contains name then splitChar ':' val
  else [val]

/-- Bash expands `BASH_ENV` and `ENV` before opening the file, and the loader
expands `$ORIGIN`, `$LIB` and `$PLATFORM`. The value is then not the path. -/
def expands (val : String) : Bool :=
  val.toList.any fun c => c == '$' || c == '`'

/-- Every path named by the value is trusted as written. -/
def hookTrusted (p : Policy) (name val : String) : Bool :=
  !expands val && (hookPaths name val).all (underRoot p.trustedRoots)

/--
A variable is *dirty* when it selects a startup hook with a non-empty value
naming a path outside the trusted roots, or when it is an exported
`BASH_FUNC_*` and those are not allowed.
-/
def hookDirty (p : Policy) (name val : String) : Bool :=
  (hookVars.contains name && val ≠ "" && !hookTrusted p name val) ||
  (name.startsWith "BASH_FUNC_" && val ≠ "" && !p.allowBashFunc)

/-- A clean hook names only trusted paths, in every field of a list. -/
theorem hookDirty_false_paths {p : Policy} {name val : String}
    (hook : name ∈ hookVars) (set : val ≠ "") (clean : hookDirty p name val = false) :
    expands val = false ∧
      ∀ path ∈ hookPaths name val, underRoot p.trustedRoots path = true := by
  simp only [hookDirty, Bool.or_eq_false_iff] at clean
  have ht : hookTrusted p name val = true := by
    simpa [hook, set] using clean.1
  simpa [hookTrusted] using ht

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

/-- Split `PATH` on `:`. -/
def pathDirs (env : Env) : List String :=
  match Env.lookup env "PATH" with
  | some v => splitChar ':' v
  | none => []

/-- Normalized path components of an absolute path string. -/
def pathSegs (s : String) : List String :=
  (splitChar '/' s).filter (fun x => x ≠ "")

/-- An empty PATH component denotes the current directory. -/
def candidate (dir cmd : String) : String :=
  if dir.isEmpty then cmd else dir ++ "/" ++ cmd

def World.hasExec (w : World) (dir cmd : String) : Bool :=
  (w.executable (candidate dir cmd)).isOk

/-- A slash bypasses PATH search. Follow symlinks and check credentials in
the same filesystem as execve. -/
def World.pathLookup (w : World) (env : Env) (cmd : String) :
    Option (String × ImageIdentity) :=
  let paths := if cmd.contains '/' then [cmd] else (pathDirs env).map (candidate · cmd)
  paths.findSome? fun path =>
    (w.executable path).toOption.map (path, ·)

private theorem image_some_iff {p path : String} {id : ImageIdentity}
    {r : Except PosixFS.Errno ImageIdentity} :
    r.toOption.map (p, ·) = some (path, id) ↔ p = path ∧ r = .ok id := by
  cases r <;> simp [Except.toOption]

private theorem image_none_iff {p : String} {r : Except PosixFS.Errno ImageIdentity} :
    r.toOption.map (p, ·) = none ↔ r.isOk = false := by
  cases r <;> simp [Except.toOption, Except.isOk, Except.toBool]

/-- A slash bypasses PATH even when the direct lookup fails. -/
theorem World.pathLookup_of_slash {w : World} {env : Env} {cmd : String}
    (slash : cmd.contains '/' = true) :
    w.pathLookup env cmd = (w.executable cmd).toOption.map (cmd, ·) := by
  simp [pathLookup, slash]

/-- The successful component is preceded only by failed probes. The suffix
is unconstrained, so duplicates and later executable names are allowed. -/
theorem World.pathLookup_eq_some_iff {w : World} {env : Env} {cmd path : String}
    {id : ImageIdentity} (bare : cmd.contains '/' = false) :
    w.pathLookup env cmd = some (path, id) ↔
      ∃ before dir after, pathDirs env = before ++ dir :: after ∧
        candidate dir cmd = path ∧ w.executable (candidate dir cmd) = .ok id ∧
        ∀ d ∈ before, w.hasExec d cmd = false := by
  simp only [pathLookup, bare, Bool.false_eq_true, ↓reduceIte, List.findSome?_map,
    List.findSome?_eq_some_iff, Function.comp_apply, image_some_iff, image_none_iff,
    hasExec, and_assoc]

/-- This characterizes failure without selecting an errno. -/
theorem World.pathLookup_eq_none_iff {w : World} {env : Env} {cmd : String}
    (bare : cmd.contains '/' = false) :
    w.pathLookup env cmd = none ↔ ∀ d ∈ pathDirs env, w.hasExec d cmd = false := by
  simp only [pathLookup, bare, Bool.false_eq_true, ↓reduceIte, List.findSome?_map,
    List.findSome?_eq_none_iff, Function.comp_apply, image_none_iff, hasExec]

theorem World.executable_of_pathLookup {w : World} {env : Env} {cmd path : String}
    {id : ImageIdentity} (hit : w.pathLookup env cmd = some (path, id)) :
    w.executable path = .ok id := by
  cases slash : cmd.contains '/' with
  | true =>
    rw [pathLookup_of_slash slash, image_some_iff] at hit
    exact hit.1 ▸ hit.2
  | false =>
    obtain ⟨_, _, _, _, rfl, loaded, _⟩ := (pathLookup_eq_some_iff slash).mp hit
    exact loaded

end BashLean.OS
