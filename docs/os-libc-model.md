# Filesystem, process and startup semantics

The shell issues typed requests to one Linux world. The default world has
one process (PID 1), a root directory and an empty descriptor table. The
caller supplies the environment, inherited descriptors and filesystem
contents for a particular execution.

## Modules

### `BashLean.OS.Path`

- `Path := List String` — component list.
- `normalize` — POSIX lexical normalization: removes empty components and `.`,
  resolves `..` against the component stack with a `/` clamp.
- `normalize_clean`, `normalize_idempotent`, `normalize_dot`,
  `normalize_dotdot_push` — normalization invariants.
- `resolve link? fuel full` — symlink resolution with explicit loop bound;
  self-referential links return `(_, false)`.
- `isPrefixOf`, `dropPrefix`, `resolveInMount` — mount boundaries; the result
  of `resolveInMount` is always under the mount point (`resolveInMount_prefix`).

### `BashLean.PosixFS`

The [in-tree library](../BashLean/PosixFS.lean) adapts the MIT-licensed
[lean-posixfs sources](https://github.com/LW-54/lean-posixfs/tree/fcdccd40a5987680d73f5110c04a484e76476869).
[NOTICE](../NOTICE) contains the upstream license and SibylFS attribution.

- `FSState` stores inodes, open-file descriptions, processes, locks and a clock.
  Each process owns its credentials, groups, cwd, umask and descriptors.
  Closing and duplicating descriptors affect references to shared offsets
  and status flags. Close-on-exec belongs to each descriptor.
- `evalOp` produces possible outcomes for a profile. `StepPosix` also covers
  short I/O and directory order. Filesystem operations include path traversal,
  metadata, links, extended attributes, advisory locks and rename exchange.
- `Proofs.stepPosix_preserves_wf` preserves directory acyclicity, referential
  integrity and lock consistency. `Proofs.stepPosix_err_preserves_state`
  covers errors. The separate `CrashState` semantics distinguishes live and
  durable inodes. `Conformance` states obligations for implementations and
  proves trace inclusion given a forward simulation.

### `BashLean.OS.Vfs`, `Pipes` and `Step`

`World.fs` is the same `FSState` used by the filesystem proofs. The active
process has an environment, image and argument vector. Suspended processes
retain theirs in `inactive`. A fork copies descriptors and shares open-file
descriptions. The scheduler selects a process with `switchTo`. An `exitTo`
closes the exiting process's descriptors, drops its table and resumes a
live process.

`OS.run` returns a typed result, events and the next world. `OS.step` is
its graph. Ordinary requests use `Request.syscall` and the first Linux
outcome. Failed attempts carry the errno. Empty or unspecified outcomes
return `unsupported`. Use the dedicated `fork` and `execve` requests for
process creation and image loading.

An anonymous pipe uses two open-file descriptions and a byte queue keyed
by an unnamed inode. Reads consume bytes. An empty pipe with writers
blocks or returns `EAGAIN` in nonblocking mode. The last writer closing
allows EOF after the queue drains. Writes with no reader return `EPIPE`.
Capacity is fixed at 65,536 bytes with a 4,096-byte atomic write limit.
A blocked result leaves the world unchanged so a scheduler can retry it.

The executable profile uses the lowest free descriptor starting at zero,
including after close. A symlink target's trailing slash constrains the
target directory even when more path components follow.

### `BashLean.OS.Env`

- `Env` — ordered `NAME=value` list; `Env.lookup` first occurrence wins,
  `Env.set` updates in place or appends; `Env.lookup_set_same`.
- `hookVars` — `LD_PRELOAD`, `LD_AUDIT`, `LD_LIBRARY_PATH`, `GCONV_PATH`,
  `LOCPATH`, `TZDIR`, `HOSTALIASES`, `BASH_ENV`, `ENV`; `BASH_FUNC_*` is
  checked separately.
- `Policy` — trusted roots and whether `BASH_FUNC_*` exports are allowed.
- `underRoot` — an absolute path at or below a trusted root. Roots match
  whole components, so `/usr` does not cover `/usr-evil`. A path containing
  `..` is never trusted because the model does not resolve symlinks here.
  `underRoot_sound` states this on path components.
- `hookPaths` — the paths a hook value names. `LD_PRELOAD` is split on
  colons and spaces, `LD_LIBRARY_PATH` on colons and semicolons, and the
  other search lists on colons. An empty field of a search list is the
  current directory and is not trusted. `LD_PRELOAD` skips empty fields.
- `hookDirty` — a non-empty hook variable that names any path outside the
  trusted roots, or a non-empty `BASH_FUNC_*` not allowed by policy. A hook
  value containing `$` or a backquote is always dirty, since Bash and the
  loader expand it before use. `hookDirty_false_paths` shows that a clean
  hook names only trusted paths.
- `dirtyVars_nil_iff` — no dirty variable iff every variable is clean.
- `splitChar` — structural split of a string on one character (empty fields
  kept); `pathDirs` splits `PATH` on `:` with it, and `pathSegs` yields the
  non-empty `/`-separated components of a directory path.
- `World.hasExec`, `World.pathLookup` — `PATH` searched left to right for an
  executable regular file.
- `World.pathLookup_of_slash` — names containing `/` use only the supplied
  path, including on failure. For other names, `World.pathLookup_eq_some_iff`
  splits `pathDirs` at the selected component. Every earlier probe fails,
  and the selected path yields exactly the returned inode and bytes.
  `World.pathLookup_eq_none_iff` characterizes failure of every component.
  Empty components search the current directory. An absent `PATH` supplies
  no components to lookup. Shell startup handles that case separately in
  `World.startupPathDirs`. Lookup does not classify failures by errno
  or model Bash's command hash table.

### Image contracts and refinement

`execve` resolves an executable regular file, applies the descriptor sweep
and installs the supplied environment and arguments. `ImageIdentity` pairs
an inode with its bytes at load time. A contract can inspect the new
world and relate it to a finite event sequence, resulting world and optional
exit status. `Contracts` maps identities to optional relations. A missing
contract permits arbitrary effects. `ExecPrefix` includes failed loads,
partial startup traces and prefixes admitted by the loaded image.

- `OS.step_preserves_wf` lifts the filesystem invariant through every request,
  including pipe allocation, fork and exit.
- `OS.syscall_refines` relates ordinary results to `StepPosix` under explicit
  non-pipe and non-process premises. `OS.fork_shares` preserves the shared
  descriptions. `OS.execve_failed` preserves the world on load error.
- `OS.Dup2Step` abbreviates a successful `dup2` step and its syscall
  event. `OS.dup2_bad_source` and `OS.dup2_self` distinguish a missing
  source (EBADF) from duplicating a valid descriptor onto itself. Both
  preserve the world, including close-on-exec flags.
- `OS.dup2_replace` gives the exact process table for a valid source and
  a different target. Only the target entry of the caller is replaced.
  It shares the source's open file description with close-on-exec cleared.
  The open file and inode tables stay unchanged. Closing the old target
  can affect locks.
- `OS.dup2_order` constructs both orders of two successful copies for
  pairwise distinct descriptor numbers `a`, `b` and `c`, with `a` and
  `b` open. After `a → b` then `b → c`, both refer to the original
  description of `a`. In reverse order, `c` retains the original
  description of `b`. The final entries at `c` agree exactly when `a`
  and `b` originally shared an open file description ID.
  These are properties of the modeled requests.
  Bash still needs to translate redirections into such requests.
- `OS.execve_of_pathLookup` turns a successful lookup into an `OS.step`
  loading that image in the same world, for any arguments and new environment.
  This step can be used directly with `OS.execve_loaded` and `OS.execve_cloexec`.
  Changing permissions between lookup and load can invalidate the result.
- `OS.execve_cloexec` lifts descriptor removal and retention for tables with
  unique keys. `OS.startup_no_hijack` applies the captured precondition to
  the **loaded** world and covers every initial segment of its startup events.

### `BashLean.OS.Precondition`

- `LiveEnvSnapshot` — `environ` and `writableDirs` captured at init.
- `World.startupPathDirs` — the directories a starting shell searches. When
  `PATH` is absent, Bash installs the path chosen when it was built, modeled
  by `World.defaultPath`. The default is the upstream value, which ends with
  the current directory. Set the field for a Bash built with another path.
  An empty `PATH` is kept. `unset PATH` in a running shell is not modeled.
- Use `w.pathLookup w.startupSearchEnv cmd` for a command search at
  startup. `World.pathDirs_startupSearchEnv` proves that this lookup
  uses exactly `w.startupPathDirs`, including repeated or empty entries.
  The failure and slash rules of `World.pathLookup` still apply.
  The search view leaves `w.environ` unchanged. Pass the intended export
  list separately to `execve`.
- `World.writablePathDirs` — computed directly from the world: the startup
  search directories whose inode in `w.fs` is writable.
- `absent_path_rejected` — without `PATH`, no policy accepts a world whose
  built-in path searches a writable current directory.
- `Captures s w` — snapshot fidelity: `s.environ = w.environ` and the
  recorded writable dirs are exactly `w.writablePathDirs`.
- `Ready p w` — independent semantic predicate over the world: no dirty hook
  variable in `w.environ`, every writable `PATH` dir of `w` under a trusted
  root.
- `checkEnvPrecondition s p` — decidable: dirty list empty and every captured
  writable dir trusted.
- `snapshot_sound` — `Captures s w → checkEnvPrecondition s p = true →
  Ready p w`.  Both halves of `Captures` are consumed: the clean environment
  is transported through `hcap.1`, and trust of the world's writable `PATH`
  dirs through `hcap.2`.
- `startup_lookup_trusted` connects a faithful, passing snapshot with
  a successful bare-name lookup in the same world. The chosen component
  produces the returned executable image, all earlier probes fail, and
  every writable entry through the chosen component has a trusted
  spelling. This says nothing about trust of symlink targets. A search
  can still succeed in an untrusted directory without write permission.
  The loaded world's startup check is a separate obligation.
- `evalOS p s` — snapshot startup events (`hookEvents` for each dirty hook,
  `pathEvents` / `execEvent` for each untrusted writable dir).
- `evalWorldOS p w` — world startup semantics computed directly from
  `w.environ` and `w.writablePathDirs`.
- `evalOS_no_hijack`, `evalWorldOS_no_hijack` — a passing
  `checkEnvPrecondition` on a capturing snapshot is genuinely used to prove no
  hijack event is emitted, for snapshots and for worlds.
- Paired worlds: `worldClean` is `Ready`, captured by `snapWorldClean`
  (accepted) and emits no events; `worldWritablePath` (`PATH=/tmp` with a
  writable `/tmp` inode) is not ready and rejects every capturing snapshot;
  `worldLD` (`LD_PRELOAD=/tmp/evil.so`) and `worldBashEnv`
  (`BASH_ENV=/tmp/evil.sh`) are not ready, reject every capturing snapshot,
  and emit `hookEvent` under `evalWorldOS`.

Real environments are preserved: `PATH`, `HOME`, virtualenvs and toolchains
are ordinary variables; only policy-relative dirty hooks or writable `PATH`
directories fail the check, and nothing clears the environment.


## Scope and execution

Paths, arguments and environment values use Lean strings. File contents
and pipe data are bytes. Arbitrary non-UTF-8 names, scheduler fairness,
signal delivery, ELF decoding and loader internals remain outside this
profile. Mount clamping is a separate path lemma. The startup policy checks
string prefixes and the specified environment hooks. Its guarantee ends at
startup and depends on snapshot fidelity. External effects have their own
contract. Pipe metadata queries and advisory locks return `unsupported`.

Run `lake env lean tests/OS.lean` after `lake build`. The standalone
`posix-oracle` accepts tab-separated filesystem commands. For example,
this sequence creates a file and reads back two bytes without moving
the shared offset.

```sh
printf 'OPEN\t1\t/f\tcreat,rdwr\t420\nWRITE\t1\t0\t00ff\nPREAD\t1\t0\t2\t0\nQUIT\n' |
  .lake/build/bin/posix-oracle
```

Use `OUTCOMES` before an operation to inspect choices without committing
a change. The oracle exposes the underlying filesystem evaluator.
Shell processes, pipes and image contracts use the typed OS interface.
