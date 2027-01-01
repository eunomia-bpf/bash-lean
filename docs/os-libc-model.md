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
- `pathDirs`, `World.hasExec`, `World.pathLookup` — `PATH` split on `:` and
  searched left to right for an executable regular file.
- `ImageIdentity`, `ExternalSemantics`, `Contracts` — external commands are
  summarized by a contract keyed by image identity; unknown images return
  `none` and admit arbitrary effects.  No per-command dispatch lives in Bash.

### `BashLean.OS.Precondition`

- `LiveEnvSnapshot` — `environ` and `writableDirs` captured at init.
- `Captures s w` — snapshot fidelity: environment equality and the recorded
  writable dirs are exactly the writable `PATH` dirs of the world.
- `Ready p s w` — independent semantic predicate: no dirty hook variable,
  every writable dir under a trusted root, environment unchanged.
- `checkEnvPrecondition s p` — decidable: dirty list empty and every writable
  dir trusted.
- `snapshot_sound` — `Captures s w → checkEnvPrecondition s p = true →
  Ready p s w`.
- `evalOS p s` — explicit startup semantics emitting concrete hijack events:
  `hookEvents` for each dirty hook and `pathEvents` (`execEvent`) for each
  untrusted writable dir.
- `evalOS_no_hijack` — a passing `checkEnvPrecondition` is genuinely used to
  prove no hijack event is emitted.
- Paired witnesses: `snapClean` is accepted with an empty event list;
  `snapLD` (`LD_PRELOAD=/tmp/evil.so`) and `snapBashEnv`
  (`BASH_ENV=/tmp/evil.sh`) fail the precondition and emit `hookEvent`.

Real environments are preserved: `PATH`, `HOME`, virtualenvs and toolchains
are ordinary variables; only policy-relative dirty hooks or writable `PATH`
directories fail the check, and nothing clears the environment.
