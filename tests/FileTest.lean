import BashLean.Semantics.ControlFlow
import BashLean.Semantics.FileTest

/-! Behavioural checks for `[[ … ]]` file tests over the OS filesystem,
driven through the parser and evaluator against a fixture world.

The fixture has a regular file `/f` (mode 0o644, uid/gid 0, content
`hello`), an empty file `/empty` (mode 0o644), a directory `/d`
(mode 0o755), an executable `/x` (mode 0o755, content `x`), a
symlink `/link` pointing at `/f`, a setuid file `/su` (mode 0o4755),
and a sticky directory `/sticky` (mode 0o1755). `/f` has mtime
`⟨10, 0⟩` and `/empty` mtime `⟨5, 0⟩`, so `/f` is newer than
`/empty` and `/` (mtime `⟨1, 0⟩`).

The calling process is root (pid 1, uid/gid 0, cwd `/`), so
`checkPerm` grants read/write and, for the executable check, an
any-execute bit. Tamper negatives strip every permission bit, so
even root fails `-x` on a non-directory, and set only the setgid
bit, flipping `-g`.
-/

open BashLean.Semantics BashLean.Parser BashLean.OS BashLean.PosixFS

def fileIno : InodeId := 1
def emptyIno : InodeId := 2
def dirIno : InodeId := 3
def execIno : InodeId := 4
def linkIno : InodeId := 5
def suIno : InodeId := 6
def stickyIno : InodeId := 7

/-- The fixture filesystem: the initial root plus the inodes above,
each named from the root. -/
def fixtureFs : FSState :=
  { FSState.init with
    inodes := [(0, ⟨.dir, 0x01ED, 0, 0,
        .dir (some 0) [("f", fileIno), ("empty", emptyIno), ("d", dirIno),
          ("x", execIno), ("link", linkIno), ("su", suIno),
          ("sticky", stickyIno)], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩),
      (fileIno, ⟨.file, 0x01A4, 0, 0, .file "hello".toUTF8.toList, ⟨1, 0⟩, ⟨10, 0⟩, ⟨1, 0⟩, []⟩),
      (emptyIno, ⟨.file, 0x01A4, 0, 0, .file [], ⟨1, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩, []⟩),
      (dirIno, ⟨.dir, 0x01ED, 0, 0, .dir (some 0) [], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩),
      (execIno, ⟨.file, 0x01ED, 0, 0, .file "x".toUTF8.toList, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩),
      (linkIno, ⟨.symlink, 0x01FF, 0, 0, .symlink "/f", ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩),
      (suIno, ⟨.file, 0x09ED, 0, 0, .file "x".toUTF8.toList, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩),
      (stickyIno, ⟨.dir, 0x03ED, 0, 0, .dir (some 0) [], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩)]
    nextIno := 8 }

/-- The fixture world: the fixture filesystem with the default
process, descriptor and pipe state. -/
def fixtureWorld : World := { fs := fixtureFs }

/-- Run a source string from the fixture world with enough fuel;
`none` when it parses or evaluates outside the modelled fragment. -/
def runFixture (src : String) : Option FlowResult :=
  match parseScript {} src.toByteArray with
  | .parsed script _ => evalScript 64 (fixtureWorld, []) script
  | .failed _ => none

def fixtureStatus (src : String) : Option UInt8 := (runFixture src).map (fun p => flowStatus p.1)

-- Existence, kind and size.
#guard fixtureStatus "[[ -e /f ]]" == some 0
#guard fixtureStatus "[[ -e /missing ]]" == some 1
#guard fixtureStatus "[[ -a /f ]]" == some 0
#guard fixtureStatus "[[ -f /f ]]" == some 0
#guard fixtureStatus "[[ -f /d ]]" == some 1
#guard fixtureStatus "[[ -f /link ]]" == some 0
#guard fixtureStatus "[[ -d /d ]]" == some 0
#guard fixtureStatus "[[ -d /f ]]" == some 1
#guard fixtureStatus "[[ -d / ]]" == some 0
#guard fixtureStatus "[[ -s /f ]]" == some 0
#guard fixtureStatus "[[ -s /empty ]]" == some 1
#guard fixtureStatus "[[ -s /d ]]" == some 1
#guard fixtureStatus "[[ -s /missing ]]" == some 1

-- Symlink tests inspect the final component, not its target.
#guard fixtureStatus "[[ -h /link ]]" == some 0
#guard fixtureStatus "[[ -L /link ]]" == some 0
#guard fixtureStatus "[[ -h /f ]]" == some 1
#guard fixtureStatus "[[ -L /f ]]" == some 1
#guard fixtureStatus "[[ -h /missing ]]" == some 1

-- Permissions through the model's `checkPerm`.
#guard fixtureStatus "[[ -r /f ]]" == some 0
#guard fixtureStatus "[[ -w /f ]]" == some 0
#guard fixtureStatus "[[ -x /x ]]" == some 0
#guard fixtureStatus "[[ -x /f ]]" == some 1
#guard fixtureStatus "[[ -x /missing ]]" == some 1
#guard fixtureStatus "[[ -r /d ]]" == some 0

-- Mode bits and ownership.
#guard fixtureStatus "[[ -u /su ]]" == some 0
#guard fixtureStatus "[[ -u /f ]]" == some 1
#guard fixtureStatus "[[ -g /f ]]" == some 1
#guard fixtureStatus "[[ -k /sticky ]]" == some 0
#guard fixtureStatus "[[ -k /d ]]" == some 1
#guard fixtureStatus "[[ -O /f ]]" == some 0
#guard fixtureStatus "[[ -G /f ]]" == some 0
#guard fixtureStatus "[[ -O /missing ]]" == some 1

-- Kinds the model has no inodes for answer false.
#guard fixtureStatus "[[ -b /f ]]" == some 1
#guard fixtureStatus "[[ -c /f ]]" == some 1
#guard fixtureStatus "[[ -p /f ]]" == some 1
#guard fixtureStatus "[[ -S /f ]]" == some 1
#guard fixtureStatus "[[ -t 0 ]]" == some 1
#guard fixtureStatus "[[ -N /f ]]" == some 1

-- Binary tests over resolved inodes.
#guard fixtureStatus "[[ /f -ef /f ]]" == some 0
#guard fixtureStatus "[[ /f -ef /link ]]" == some 0
#guard fixtureStatus "[[ /f -ef /empty ]]" == some 1
#guard fixtureStatus "[[ /f -ef /missing ]]" == some 1
#guard fixtureStatus "[[ /f -nt /empty ]]" == some 0
#guard fixtureStatus "[[ /empty -nt /f ]]" == some 1
#guard fixtureStatus "[[ /f -nt /f ]]" == some 1
#guard fixtureStatus "[[ /empty -ot /f ]]" == some 0
#guard fixtureStatus "[[ /f -ot /empty ]]" == some 1
-- A file that exists is newer than one that does not.
#guard fixtureStatus "[[ /f -nt /missing ]]" == some 0
#guard fixtureStatus "[[ /missing -ot /f ]]" == some 0
#guard fixtureStatus "[[ /f -ot /missing ]]" == some 1
#guard fixtureStatus "[[ /missing -nt /f ]]" == some 1
#guard fixtureStatus "[[ /missing -nt /missing ]]" == some 1
#guard fixtureStatus "[[ /missing -ot /missing ]]" == some 1

-- File tests compose with negation, conjunction and expansion.
#guard fixtureStatus "[[ ! -e /missing ]]" == some 0
#guard fixtureStatus "[[ -e /f && -f /f ]]" == some 0
#guard fixtureStatus "[[ -e /f && -d /f ]]" == some 1
#guard fixtureStatus "[[ -e /missing || -e /f ]]" == some 0
#guard fixtureStatus "F=/f; [[ -f $F ]]" == some 0
#guard fixtureStatus "[[ -e /f ]]; [[ -e /missing ]]" == some 1
#guard fixtureStatus "[[ -e /missing ]]; [[ -e /f ]]" == some 0
#guard fixtureStatus "if [[ -f /f ]]; then true; else false; fi" == some 0
#guard fixtureStatus "if [[ -d /f ]]; then true; else false; fi" == some 1

-- Unmodelled tests still reject.
#guard fixtureStatus "[[ -o verbose ]]" == none
#guard fixtureStatus "[[ -R F ]]" == none
#guard fixtureStatus "[[ -v F ]]" == some 1
#guard fixtureStatus "F=x; [[ -v F ]]" == some 0
#guard fixtureStatus "[[ -z '' ]]" == some 0

/-- The fixture with every permission bit stripped from `/f`. -/
def strippedWorld : World :=
  { fixtureWorld with
    fs := { fixtureFs with
      inodes := (fileIno, ⟨.file, 0, 0, 0, .file "hello".toUTF8.toList, ⟨1, 0⟩, ⟨10, 0⟩, ⟨1, 0⟩, []⟩) ::
        fixtureFs.inodes.erase fileIno } }

/-- Run a source string from the stripped world. -/
def runStripped (src : String) : Option FlowResult :=
  match parseScript {} src.toByteArray with
  | .parsed script _ => evalScript 64 (strippedWorld, []) script
  | .failed _ => none

def strippedStatus (src : String) : Option UInt8 := (runStripped src).map (fun p => flowStatus p.1)

-- Tamper negative: with mode 0, root still fails `-x` on a
-- non-directory (the model's one root exception), while read and
-- write stay granted by root's bypass.
#guard strippedStatus "[[ -x /f ]]" == some 1
#guard strippedStatus "[[ -r /f ]]" == some 0
#guard strippedStatus "[[ -w /f ]]" == some 0
#guard strippedStatus "[[ -e /f ]]" == some 0

/-- The fixture with only the setgid bit set on `/f`. -/
def setgidWorld : World :=
  { fixtureWorld with
    fs := { fixtureFs with
      inodes := (fileIno, ⟨.file, 0x0400, 0, 0, .file "hello".toUTF8.toList, ⟨1, 0⟩, ⟨10, 0⟩, ⟨1, 0⟩, []⟩) ::
        fixtureFs.inodes.erase fileIno } }

def runSetgid (src : String) : Option FlowResult :=
  match parseScript {} src.toByteArray with
  | .parsed script _ => evalScript 64 (setgidWorld, []) script
  | .failed _ => none

def setgidStatus (src : String) : Option UInt8 :=
  (runSetgid src).map (fun p => flowStatus p.1)

-- Tamper negative: the setgid bit flips `-g`, and `-u` stays false.
#guard setgidStatus "[[ -g /f ]]" == some 0
#guard setgidStatus "[[ -u /f ]]" == some 1
#guard setgidStatus "[[ -r /f ]]" == some 0
