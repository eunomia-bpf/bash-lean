# OS, `libc` and `ld.so` model

`BashLean/OS/` is Layer L0 of the architecture.  It models the Linux process
world the shell runs in, without restricting the user's real environment.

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

### `BashLean.OS.Vfs`

- `FileKind` (`file`, `dir`, `symlink`), `Mode`, `Inode`, `FileObj`, `World`
  (`environ`, `fs`, `cwd`, ordered `fd` table, `nextFd`, `uid`).
- `Request a` (`noop`, `mkdir`, `openFile`, `close`, `dup`, `readFd`,
  `writeFd`, `stat`), `Event` (`openEvent`, `writeEvent`, `execEvent`,
  `hookEvent`), `OS.run`, `OS.step`.
- `OS.step` is functional (`OS.step_det`).
- `Pipe`, `OpenFile`, `pipeRead?` for pipes, offsets and `CLOEXEC`.

### `BashLean.OS.Env`

- `Env` — ordered `NAME=value` list; `Env.lookup` first occurrence wins,
  `Env.set` updates in place or appends; `Env.lookup_set_same`.
- `hookVars` — `LD_PRELOAD`, `LD_AUDIT`, `LD_LIBRARY_PATH`, `GCONV_PATH`,
  `LOCPATH`, `TZDIR`, `HOSTALIASES`, `BASH_ENV`, `ENV`; `BASH_FUNC_*` is
  checked separately.
- `Policy` — trusted roots and whether `BASH_FUNC_*` exports are allowed.
- `hookDirty` — a non-empty hook variable outside the trusted roots, or a
  non-empty `BASH_FUNC_*` not allowed by policy.
- `dirtyVars_nil_iff` — no dirty variable iff every variable is clean.
- `splitChar` — structural split of a string on one character (empty fields
  kept); `pathDirs` splits `PATH` on `:` with it, and `pathSegs` yields the
  non-empty `/`-separated components of a directory path.
- `World.hasExec`, `World.pathLookup` — `PATH` searched left to right for an
  executable regular file.
- `ImageIdentity`, `ExternalSemantics`, `Contracts` — external commands are
  summarized by a contract keyed by image identity; unknown images return
  `none` and admit arbitrary effects.  No per-command dispatch lives in Bash.

### `BashLean.OS.Precondition`

- `LiveEnvSnapshot` — `environ` and `writableDirs` captured at init.
- `World.writablePathDirs` — computed directly from the world: the `PATH`
  directories of `w.environ` whose inode in `w.fs` is writable.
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
