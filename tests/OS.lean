import BashLean.OS.PipeInstall

/-! Exercise the public request boundary, including errors and observations. -/

open BashLean.OS BashLean.PosixFS
namespace KernelTests

abbrev Test := StateT World Option Unit

def expect {α : Type} [DecidableEq α] (request : Request α) (result : Result α) : Test := do
  let w ← get
  let (actual, events, next) := OS.run w request
  guard (actual == result && events.length == 1)
  match actual with
  | .ok _ => set next
  | _ => guard (w == next)

def call (op : PosixOp) (r : PosixResult := .okUnit) : Test :=
  expect (.syscall op) (.ok r)

def passes (t : Test) : Bool := (t.run {}).isSome

def rw : OpenFlags := { access := .rdwr, creat := true }

-- Each table starts empty. Reuse the lowest hole even after a high dup2.
#guard passes do
  call (.open "/f" rw) (.okFd 0)
  call (.dup2 0 20) (.okFd 20)
  call (.dup 0) (.okFd 1)
  call (.close 0)
  call (.open "/g" rw) (.okFd 0)
  call (.close 1)
  call (.dup 20) (.okFd 1)
  call (.write 1 [0, 255]) (.okNat 2)
  call (.lseek 20 .set 0) (.okNat 0)
  call (.read 1 3) (.okBytes [0, 255])
  call (.read 0 3) (.okBytes [])
  expect (.syscall (.close 7)) (.error .EBADF)

-- CLOEXEC is per descriptor. Replacing a distinct target clears it even
-- if the descriptors already share the same open file description.
#guard passes do
  call (.open "/file" { rw with cloexec := true }) (.okFd 0)
  call (.dup 0) (.okFd 1)
  call (.fsetfd 1 true)
  let before ← get
  call (.dup2 0 0) (.okFd 0)
  guard ((← get) == before)
  expect (.syscall (.dup2 9 9)) (.error .EBADF)
  expect (.syscall (.dup2 9 1)) (.error .EBADF)
  call (.dup2 0 1) (.okFd 1)
  call (.fgetfd 0) (.okBool true)
  call (.fgetfd 1) (.okBool false)
  call (.fsetfl 1 true true)
  call (.fgetfl 0) (.okStatusFlags .rdwr true true false)

-- A bad source leaves the last writer alive. Replacing that writer
-- with a read end permits EOF, without closing the source.
#guard passes do
  expect (.pipe false false) (.ok (0, 1))
  expect (.syscall (.dup2 9 1)) (.error .EBADF)
  expect (.syscall (.read 0 1)) .blocked
  call (.dup2 0 1) (.okFd 1)
  call (.read 0 1) (.okBytes [])
  call (.read 1 1) (.okBytes [])

-- Reproduce the two redirection orders with one initial output description.
def redirectOrder (fileFirst : Bool) : Test := do
  call (.open "/original" rw) (.okFd 0)
  call (.dup 0) (.okFd 1)
  call (.open "/target" rw) (.okFd 2)
  call (.dup 2) (.okFd 3)
  let before ← get
  guard (before.fdEntry 1 != before.fdEntry 3)
  if fileFirst then call (.dup2 3 1) (.okFd 1)
  call (.dup2 1 2) (.okFd 2)
  if !fileFirst then call (.dup2 3 1) (.okFd 1)
  let after ← get
  guard (after.fdEntry 1 == before.fdEntry 3)
  guard (after.fdEntry 2 == before.fdEntry (if fileFirst then 3 else 1))
  call (.write 1 [65]) (.okNat 1)
  call (.write 2 [66]) (.okNat 1)
  call (.pread 3 8 0) (.okBytes (if fileFirst then [65, 66] else [65]))
  call (.pread 0 8 0) (.okBytes (if fileFirst then [] else [66]))

#guard passes (redirectOrder true)
#guard passes (redirectOrder false)

-- The child has a separate cwd and descriptor table but advances the
-- inherited open-file offset even after the name is unlinked.
#guard passes do
  call (.mkdir "/sub")
  call (.open "f" rw) (.okFd 0)
  call (.write 0 [1, 2, 3]) (.okNat 3)
  call (.lseek 0 .set 0) (.okNat 0)
  expect .fork (.ok 2)
  expect (.switchTo 2) (.ok ())
  call (.chdir "/sub")
  call (.unlink "../f")
  call (.read 0 2) (.okBytes [1, 2])
  call (.close 0)
  expect (.exitTo 1 0) (.ok ())
  expect (.switchTo 2) (.error .EINVAL)
  call (.read 0 1) (.okBytes [3])
  expect (.syscall (.stat "f")) (.error .ENOENT)
  call (.chdir "sub")

-- An inherited writer prevents EOF until every duplicate is closed.
#guard passes do
  expect (.pipe false false) (.ok (0, 1))
  expect (.syscall (.read 0 8)) .blocked
  expect (.syscall (.lseek 0 .cur 0)) (.error .ESPIPE)
  expect (.syscall (.read 1 1)) (.error .EBADF)
  expect .fork (.ok 2)
  call (.close 1)
  expect (.syscall (.read 0 8)) .blocked
  expect (.switchTo 2) (.ok ())
  call (.dup 1) (.okFd 2)
  call (.close 1)
  call (.write 2 [0, 255, 9]) (.okNat 3)
  expect (.switchTo 1) (.ok ())
  call (.read 0 2) (.okBytes [0, 255])
  call (.read 0 2) (.okBytes [9])
  expect (.syscall (.read 0 1)) .blocked
  expect (.switchTo 2) (.ok ())
  expect (.exitTo 1 0) (.ok ())
  call (.read 0 2) (.okBytes [])

#guard passes do
  expect (.pipe true true) (.ok (0, 1))
  expect (.syscall (.read 0 8)) (.error .EAGAIN)
  call (.read 0 0) (.okBytes [])
  call (.write 1 (List.replicate (pipeCapacity - 1) 42)) (.okNat (pipeCapacity - 1))
  expect (.syscall (.write 1 [1,2])) (.error .EAGAIN)
  call (.write 1 [1]) (.okNat 1)
  call (.close 0)
  expect (.syscall (.write 1 [2])) (.error .EPIPE)

-- Distinct images can have the same name. Lookup must skip a non-executable
-- file, but cannot skip an earlier executable just because another also loads.
#guard passes do
  call (.mkdir "a")
  call (.mkdir "b")
  call (.open "a/tool" rw) (.okFd 0)
  call (.write 0 [65]) (.okNat 1)
  call (.open "b/tool" rw) (.okFd 1)
  call (.write 1 [66]) (.okNat 1)
  call (.close 0)
  call (.close 1)
  let env := [("PATH", "a:b")]
  guard ((← get).pathLookup env "tool" == none)
  call (.chmod "b/tool" 0o755)
  let b : ImageIdentity := ⟨4, [66]⟩
  guard ((← get).pathLookup env "tool" == some ("b/tool", b))
  call (.chmod "a/tool" 0o755)
  let a : ImageIdentity := ⟨3, [65]⟩
  let w ← get
  guard (w.pathLookup env "tool" == some ("a/tool", a))
  guard (w.pathLookup [("PATH", "b:a")] "tool" == some ("b/tool", b))
  guard (w.pathLookup env "b/tool" == some ("b/tool", b))
  guard (w.pathLookup env "./tool" == none)
  call (.symlink "b/tool" "tool")
  let current ← get
  guard (current.pathLookup [("PATH", "missing::a")] "tool" == some ("tool", b))
  guard (current.pathLookup [("PATH", "")] "tool" == some ("tool", b))
  guard (current.pathLookup [("HOME", "/")] "tool" == none)
  guard (current.pathLookup env "./tool" == some ("./tool", b))
  let child := [("PATH", "a")]
  expect (.execve "tool" ["arg"] child) (.ok b)
  -- Changing permissions invalidates the earlier lookup.
  call (.chmod "b/tool" 0o644)
  expect (.execve "tool" ["arg"] child) (.error .EACCES)

-- The selection alone suffices to obtain the post-load properties.
example {w : World} {search env : Env} {cmd path : String} {id : ImageIdentity}
    (hit : w.pathLookup search cmd = some (path, id)) (argv : List String) :
    ∃ events w', OS.step w (.execve path argv env) (.ok id) events w' ∧
      w'.image = some id ∧ w'.argv = argv ∧ w'.environ = env := by
  obtain ⟨w', load⟩ := OS.execve_of_pathLookup hit argv env
  obtain ⟨_, image, args, installed, _⟩ := OS.execve_loaded load
  exact ⟨_, w', load, image, args, installed⟩

-- Without PATH, Bash searches its built-in path, which ends with the working
-- directory. An explicit PATH, even an empty one, replaces it.
#guard passes do
  let w ← get
  let dirs (env : Env) (w : World) := { w with environ := env }.writablePathDirs
  guard (dirs [] w == ["."])
  guard (dirs [("HOME", "/")] w == ["."])
  guard (dirs [] { w with defaultPath := "/usr/bin:/bin" } == [])
  guard (dirs [("PATH", "/usr/bin")] w == [])
  guard (dirs [("PATH", "")] w == [""])

-- Startup lookup uses the exact entries checked by the policy, including
-- the build default. The environment installed by execve is independent.
#guard passes do
  call (.mkdir "/usr")
  call (.mkdir "/usr/first")
  call (.mkdir "/work")
  call (.chdir "/work")
  for path in ["/usr/tool", "tool"] do
    call (.open path rw) (.okFd 0)
    call (.close 0)
    call (.chmod path 0o755)
  let inherited := [("HOME", "/work"), ("LANG", "C")]
  let system : ImageIdentity := ⟨4, []⟩
  let here : ImageIdentity := ⟨5, []⟩
  modify fun w => { w with defaultPath := "/usr/first:/usr", environ := inherited }
  let w ← get
  let passesCheck (v : World) :=
    checkEnvPrecondition ⟨v.environ, v.writablePathDirs⟩ policyUsr
  let lookup (v : World) (cmd : String) := v.pathLookup v.startupSearchEnv cmd
  guard (w.pathLookup w.environ "tool" == none)
  guard (Env.lookup w.startupSearchEnv "HOME" == some "/work")
  guard (w.writablePathDirs == ["/usr/first", "/usr"] && passesCheck w)
  let some (path, id) := lookup w "tool" | failure
  guard (path == "/usr/tool" && id == system)
  guard (lookup w "./tool" == some ("./tool", here))
  guard (lookup w "missing" == none)
  let first := { w with defaultPath := ".:/usr" }
  guard (lookup first "tool" == some ("./tool", here) && !passesCheck first)
  let empty := { w with environ := ("PATH", "") :: inherited }
  guard (lookup empty "tool" == some ("tool", here))
  let explicit := { first with environ := ("PATH", "/usr") :: inherited }
  guard (explicit.startupSearchEnv == explicit.environ && lookup explicit "tool" == some (path, id))
  -- An untrusted but non-writable directory can still yield a hit.
  let some proc := w.fs.procs.get w.pid | failure
  let user := { first with fs := w.fs.setProc w.pid { proc with uid := 1000, gid := 1000 } }
  guard (passesCheck user && !user.writable "." && !trustedDir policyUsr ".")
  guard (lookup user "tool" == some ("./tool", here))
  expect (.execve path ["tool"] inherited) (.ok id)
  guard ((← get).environ == inherited)
  expect (.execve path ["tool"] empty.environ) (.ok id)
  let loaded ← get
  guard (lookup loaded "tool" == some ("tool", here) && !passesCheck loaded)

-- The trust condition applies to the pre-exec search. The loaded image
-- starts with the caller's choice of arguments and environment.
example {w : World} {s : LiveEnvSnapshot} {p : Policy} {cmd path : String}
    {id : ImageIdentity} (capture : Captures s w) (check : checkEnvPrecondition s p = true)
    (bare : cmd.contains '/' = false)
    (hit : w.pathLookup w.startupSearchEnv cmd = some (path, id))
    (args : List String) (env : Env) (k : Contracts) :
    ∃ dir, ∃ loaded : World, candidate dir cmd = path ∧
      (w.writable dir = true → trustedDir p dir = true) ∧ loaded.environ = env ∧
      ExecPrefix k p w path args env
        ([.execve w.pid path args env (.ok id)] ++ evalWorldOS p loaded) loaded none := by
  obtain ⟨_, dir, _, _, selected, _, _, trusted⟩ := startup_lookup_trusted capture check bare hit
  obtain ⟨loaded, step⟩ := OS.execve_of_pathLookup hit args env
  obtain ⟨_, _, _, installed, _, _⟩ := OS.execve_loaded step
  exact ⟨dir, loaded, selected, trusted dir (by simp), installed,
    ExecPrefix.startup step (List.prefix_refl _)⟩

-- Use the same inode for PATH, symlink and direct loads. Failed execve
-- preserves CLOEXEC fds. A successful load replaces only the caller.
#guard passes do
  call (.mkdir "/bin")
  call (.open "/bin/tool" { rw with cloexec := true }) (.okFd 0)
  call (.write 0 [5, 6]) (.okNat 2)
  call (.dup 0) (.okFd 1)
  call (.symlink "/bin/tool" "/alias")
  expect (.execve "/missing" [] []) (.error .ENOENT)
  expect (.execve "/alias" [] []) (.error .EACCES)
  call (.fgetfd 0) (.okBool true)
  call (.chmod "/bin/tool" 0o755)
  let env := [("PATH", "/absent:/bin"), ("LD_PRELOAD", "/tmp/hook")]
  let id : ImageIdentity := ⟨2, [5, 6]⟩
  guard ((← get).pathLookup env "tool" == some ("/bin/tool", id))
  expect (.pipe true false) (.ok (2, 3))
  expect .fork (.ok 2)
  expect (.switchTo 2) (.ok ())
  expect (.execve "/alias" ["tool", "arg"] env) (.ok id)
  guard ((← get).argv == ["tool", "arg"])
  guard (evalWorldOS policyUsr (← get) == [.hookEvent "LD_PRELOAD", .execEvent "/bin"])
  expect (.syscall (.fgetfd 0)) (.error .EBADF)
  expect (.syscall (.fgetfd 3)) (.error .EBADF)
  call (.fgetfd 1) (.okBool false)
  expect (.switchTo 1) (.ok ())
  guard ((← get).environ == [] && (← get).image == none)
  call (.fgetfd 0) (.okBool true)
  call (.close 3)
  call (.read 2 1) (.okBytes [])

#guard Id.run do
  let (r, trace, _) := OS.run {} (.syscall (.read 7 8))
  return r == .error .EBADF && trace == [.syscall 1 (.read 7 8) (.error .EBADF)]

-- `makePipe` installs two distinct ends on a fresh inode, with the
-- requested flags, and a missing process fails with EBADF.
example {w : World} {p : ProcState} (hp : w.fs.procs.get w.pid = some p)
    (clo nb : Bool) :
    ∃ (after : World) (readFd writeFd : Fd),
      w.makePipe clo nb = (.ok (readFd, writeFd), after) ∧
      readFd ≠ writeFd ∧
      after.pipes.get w.fs.nextIno =
        some { reader := w.fs.nextOfd, writer := w.fs.nextOfd + 1,
               buffer := [] } ∧
      after.fdEntry readFd = some ⟨w.fs.nextOfd, clo⟩ ∧
      after.fdEntry writeFd = some ⟨w.fs.nextOfd + 1, clo⟩ ∧
      after.fs.openFiles.get w.fs.nextOfd =
        some { ino := w.fs.nextIno, offset := 0, canRead := true,
               canWrite := false, append := false, nonblock := nb } ∧
      after.fs.openFiles.get (w.fs.nextOfd + 1) =
        some { ino := w.fs.nextIno, offset := 0, canRead := false,
               canWrite := true, append := false, nonblock := nb } := by
  obtain ⟨after, readFd, writeFd, heq, hne, _, _, _, _, hpipe, _, _, _, hfiles,
    hread, hwrite, _, _, _, _⟩ := World.makePipe_eq clo nb hp
  refine ⟨after, readFd, writeFd, heq, hne, hpipe, hread, hwrite, ?_, ?_⟩
  · rw [hfiles]
    have hne' : w.fs.nextOfd ≠ w.fs.nextOfd + 1 := by omega
    rw [AssocMap.get_set_ne _ _ hne']
    exact AssocMap.get_set_eq _ _ _
  · rw [hfiles]; exact AssocMap.get_set_eq _ _ _

example {w : World} (h : w.fs.procs.get w.pid = none) :
    w.makePipe true true = (.error .EBADF, w) :=
  World.makePipe_missing true true h

-- A supplied contract can reject the same prefix an unknown image permits.
example (id : ImageIdentity) (w : World) :
    ¬ ExternalPrefix (fun _ => some ⟨fun _ _ _ _ => False⟩) id w [] w none := by
  simp [ExternalPrefix]

end KernelTests
