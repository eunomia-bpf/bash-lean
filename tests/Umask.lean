import BashLean.Semantics.ControlFlow

/-! Behavioural checks for the `umask` builtin, driven through the
parser on the default world (pid 1, mask `0o022`, no open
descriptors). Queries write through descriptor `1`, so a
redirection captures the printed mask; a bare query reports `1`.
-/

open BashLean.Semantics BashLean.Parser BashLean.OS BashLean.PosixFS

/-- Run a source string with enough fuel; `none` when it parses or
evaluates outside the modelled fragment. -/
def runSrc (src : String) : Option FlowResult :=
  match parseScript {} src.toByteArray with
  | .parsed script _ => evalScript 64 ({}, []) script
  | .failed _ => none

def statusOf (src : String) : Option UInt8 := (runSrc src).map (fun p => flowStatus p.1)

/-- The bytes a command wrote to the file `out` in the root
directory, or `none` when the file is absent. -/
def outBytes (src : String) : Option (Option (List UInt8)) :=
  (runSrc src).map fun p =>
    match p.2.1.fs.inodes.get FSState.rootIno with
    | some root => match root.data with
      | .dir _ entries => (entries.get "out").bind fun id =>
          match p.2.1.fs.inodes.get id with
          | some n => match n.data with
            | .file d => some d
            | _ => none
          | none => none
      | _ => none
    | none => none

/-- The active process's stored mask after a source string. -/
def maskOfRun (src : String) : Option (Option UInt32) :=
  (runSrc src).map fun p => (p.2.1.fs.procs.get p.2.1.pid).map (·.umask)

-- A set reports `0` and stores the new mask; a later query reads
-- it back. A compound's set survives; a subshell's does not.
#guard statusOf "umask 0077" == some 0
#guard maskOfRun "umask 0077" == some (some 0o77)
#guard outBytes "umask 0077; umask > out" == some (some [48, 48, 55, 55, 10])
#guard outBytes "{ umask 0077; }; umask > out" == some (some [48, 48, 55, 55, 10])
#guard outBytes "(umask 0077); umask > out" == some (some [48, 48, 50, 50, 10])
#guard maskOfRun "(umask 0077)" == some (some 0o22)
#guard statusOf "umask" == some 1
#guard outBytes "umask > out" == some (some [48, 48, 50, 50, 10])
#guard outBytes "umask 1000; umask > out" == some (some [48, 48, 48, 48, 10])
#guard outBytes "umask 7777; umask > out" == some (some [48, 55, 55, 55, 10])

-- `-p` prints the query with the `umask` prefix; `-S` prints the
-- symbolic form; `-pS` prints both. With an operand, `-S` prints
-- the new symbolic mode and `-p` prints nothing.
#guard outBytes "umask -p > out" == some (some [117, 109, 97, 115, 107, 32, 48, 48, 50, 50, 10])
#guard outBytes "umask -S > out" == some (some [117, 61, 114, 119, 120, 44, 103, 61, 114, 120, 44, 111, 61, 114, 120, 10])
#guard outBytes "umask -pS > out" == some (some [117, 109, 97, 115, 107, 32, 45, 83, 32, 117, 61, 114, 119, 120, 44, 103, 61, 114, 120, 44, 111, 61, 114, 120, 10])
#guard outBytes "umask -S 0077 > out" == some (some [117, 61, 114, 119, 120, 44, 103, 61, 44, 111, 61, 10])
#guard outBytes "umask -S 0022 > out" == some (some [117, 61, 114, 119, 120, 44, 103, 61, 114, 120, 44, 111, 61, 114, 120, 10])
#guard outBytes "umask -p 0077 > out" == some (some [])
#guard statusOf "umask -S 10000 > out" == some 1
#guard statusOf "umask -S 0077" == some 1
#guard maskOfRun "umask -S 0077" == some (some 0o77)

-- Symbolic modes apply to the allowed bits (`0o777` XOR the
-- current mask) and are validated as a whole first.
#guard maskOfRun "umask u=rwx,g=,o=" == some (some 0o77)
#guard outBytes "umask u=rwx,g=,o=; umask > out" == some (some [48, 48, 55, 55, 10])
#guard outBytes "umask u+x,g-w; umask > out" == some (some [48, 48, 50, 50, 10])
#guard outBytes "umask a=rw; umask > out" == some (some [48, 49, 49, 49, 10])
#guard outBytes "umask +x; umask > out" == some (some [48, 48, 50, 50, 10])
#guard outBytes "umask -; umask > out" == some (some [48, 48, 50, 50, 10])
#guard outBytes "umask u=rwx+rw; umask > out" == some (some [48, 48, 50, 50, 10])
#guard maskOfRun "umask u=rwx,u=" == some (some 0o722)
#guard outBytes "umask u=rwx,u=; umask -S > out" == some (some [117, 61, 44, 103, 61, 114, 120, 44, 111, 61, 114, 120, 10])
#guard maskOfRun "umask u=rwx,u=,g=,o=" == some (some 0o777)

-- Invalid modes report `1` and preserve the mask; invalid options
-- report `2` and preserve the world.
#guard statusOf "umask 10000" == some 1
#guard maskOfRun "umask 10000" == some (some 0o22)
#guard statusOf "umask 008" == some 1
#guard maskOfRun "umask 008" == some (some 0o22)
#guard statusOf "umask 77777" == some 1
#guard statusOf "umask u=XYZ" == some 1
#guard maskOfRun "umask u=XYZ" == some (some 0o22)
#guard statusOf "umask u=rwx," == some 1
#guard statusOf "umask u=g" == some 1
#guard statusOf "umask u=rw+x+y" == some 1
#guard statusOf "umask u=+x" == some 0
#guard maskOfRun "umask u=+x" == some (some 0o622)
#guard statusOf "umask -x" == some 2
#guard statusOf "umask --x" == some 2
#guard maskOfRun "umask -x" == some (some 0o22)
#guard statusOf "umask -" == some 0
#guard maskOfRun "umask -" == some (some 0o22)
#guard statusOf "umask --" == some 1
#guard maskOfRun "umask --" == some (some 0o22)

-- Extra arguments after the first mode are ignored.
#guard maskOfRun "umask 0077 0033" == some (some 0o77)
#guard statusOf "umask 0077 0033" == some 0
