import BashLean.Semantics.ControlFlow
import BashLean.Semantics.FileTest

/-! Behavioural checks for the generic `[[ … ]]` file tests, driven
through the parser and evaluator against worlds built from the OS
model's own filesystem. The fixture world has a regular file, a
directory, a symlink to the file, a dangling symlink and an empty
file, all under `/`; the default process runs as uid 0, gid 0. -/

open BashLean.Semantics BashLean.Parser BashLean.OS BashLean.PosixFS

/-- A fixture world: inode 1 is a nonempty regular file, inode 2 a
directory, inode 3 a symlink to `/f`, inode 4 a dangling symlink,
inode 5 an empty regular file. The root's directory entries name
all five. -/
def fixtureFS : FSState :=
  { FSState.init with
    inodes :=
      [(0, ⟨.dir, 0x01ED, 0, 0, .dir (some 0)
        [("f", 1), ("d", 2), ("link", 3), ("broken", 4), ("empty", 5)],
        ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩),
       (1, ⟨.file, 0x01A4, 0, 0, .file [104, 105], ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, []⟩),
       (2, ⟨.dir, 0x01ED, 0, 0, .dir (some 0) [], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩),
       (3, ⟨.symlink, 0x01FF, 0, 0, .symlink "/f", ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩),
       (4, ⟨.symlink, 0x01FF, 0, 0, .symlink "/gone", ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩),
       (5, ⟨.file, 0x01A4, 0, 0, .file [], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩)] }

def fixtureWorld : World :=
  { environ := [], image := none, argv := [], fs := fixtureFS, pid := 1,
    inactive := [], pipes := [], defaultPath := ({} : World).defaultPath }

def runSrc (w : World) (src : String) : Option FlowResult :=
  match parseScript {} src.toByteArray with
  | .parsed script _ => evalScript 64 (w, []) script
  | .failed _ => none

def statusOf (w : World) (src : String) : Option UInt8 :=
  (runSrc w src).map (fun p => flowStatus p.1)

-- Direct checks on `fileTest` / `fileTest2` over the fixture.
#guard fileTest fixtureWorld .existsE "/f" == true
#guard fileTest fixtureWorld .executable "/f" == false
#guard fileTest fixtureWorld .existsE "/broken" == false
#guard fileTest fixtureWorld .existsE "/gone" == false
#guard fileTest fixtureWorld .symlinkL "/broken" == true
#guard fileTest fixtureWorld .symlinkL "/f" == false
#guard fileTest fixtureWorld .symlinkH "/link" == true
#guard fileTest fixtureWorld .directory "/d" == true
#guard fileTest fixtureWorld .directory "/link" == false
#guard fileTest fixtureWorld .regular "/link" == true
#guard fileTest fixtureWorld .nonemptyFile "/f" == true
#guard fileTest fixtureWorld .nonemptyFile "/empty" == false
#guard fileTest fixtureWorld .nonemptyFile "/d" == false
#guard fileTest fixtureWorld .readable "/f" == true
#guard fileTest fixtureWorld .executable "/f" == false
#guard fileTest fixtureWorld .ownedUser "/f" == true
#guard fileTest fixtureWorld .ownedGroup "/f" == true
#guard fileTest fixtureWorld .setGroupId "/f" == false
#guard fileTest fixtureWorld .sticky "/f" == false
#guard fileTest2 fixtureWorld .sameFile "/f" "/link" == true
#guard fileTest2 fixtureWorld .sameFile "/f" "/empty" == false
#guard fileTest2 fixtureWorld .newer "/f" "/d" == true
#guard fileTest2 fixtureWorld .older "/f" "/d" == false
#guard fileTest2 fixtureWorld .newer "/gone" "/d" == false

-- The same tests through the parser and evaluator.
#guard statusOf fixtureWorld "[[ -e /f ]]" == some 0
#guard statusOf fixtureWorld "[[ -e /broken ]]" == some 1
#guard statusOf fixtureWorld "[[ -e /gone ]]" == some 1
#guard statusOf fixtureWorld "[[ -L /broken ]]" == some 0
#guard statusOf fixtureWorld "[[ -L /f ]]" == some 1
#guard statusOf fixtureWorld "[[ -h /link ]]" == some 0
#guard statusOf fixtureWorld "[[ -d /d ]]" == some 0
#guard statusOf fixtureWorld "[[ -d /link ]]" == some 1
#guard statusOf fixtureWorld "[[ -f /link ]]" == some 0
#guard statusOf fixtureWorld "[[ -s /f ]]" == some 0
#guard statusOf fixtureWorld "[[ -s /empty ]]" == some 1
#guard statusOf fixtureWorld "[[ -r /f ]]" == some 0
#guard statusOf fixtureWorld "[[ -w /f ]]" == some 0
#guard statusOf fixtureWorld "[[ -x /f ]]" == some 1
#guard statusOf fixtureWorld "[[ -O /f ]]" == some 0
#guard statusOf fixtureWorld "[[ -G /f ]]" == some 0
#guard statusOf fixtureWorld "[[ -g /f ]]" == some 1
#guard statusOf fixtureWorld "[[ -u /f ]]" == some 1
#guard statusOf fixtureWorld "[[ -k /f ]]" == some 1
#guard statusOf fixtureWorld "[[ -a /f ]]" == some 0
#guard statusOf fixtureWorld "[[ -a /gone ]]" == some 1
#guard statusOf fixtureWorld "[[ -b /f ]]" == some 1
#guard statusOf fixtureWorld "[[ -p /f ]]" == some 1
#guard statusOf fixtureWorld "[[ -t 1 ]]" == some 1
#guard statusOf fixtureWorld "[[ /f -ef /link ]]" == some 0
#guard statusOf fixtureWorld "[[ /f -ef /empty ]]" == some 1
#guard statusOf fixtureWorld "[[ /f -nt /d ]]" == some 0
#guard statusOf fixtureWorld "[[ /f -ot /d ]]" == some 1
#guard statusOf fixtureWorld "[[ /gone -nt /d ]]" == some 1
#guard statusOf fixtureWorld "[[ -e /f && -d /d ]]" == some 0
#guard statusOf fixtureWorld "[[ -e /gone && -d /d ]]" == some 1
#guard statusOf fixtureWorld "[[ ! -e /gone ]]" == some 0
#guard statusOf fixtureWorld "[[ -z '' ]]" == some 0
#guard statusOf fixtureWorld "[[ -n /f ]]" == some 0
#guard statusOf fixtureWorld "[[ -v HOME ]]" == some 1
#guard statusOf fixtureWorld "[[ -v HOME ]]" == some 1
#guard statusOf fixtureWorld "[[ -o pipefail ]]" == none
#guard statusOf fixtureWorld "[[ -e $UNSET ]]" == some 1
#guard statusOf fixtureWorld "[[ -e /f -a -d /d ]]" == none

/-- Tamper negatives: changing one fact in the world flips the
answer, so the tests read the filesystem rather than a constant.
`noPermWorld` strips every permission bit from `/f` and keeps its
contents, mtime and ownership; `sgidWorld` sets only the setgid
bit on `/f`. -/
def noPermFS : FSState :=
  { fixtureFS with inodes :=
    [(0, ⟨.dir, 0x01ED, 0, 0, .dir (some 0) [("f", 1), ("d", 2), ("link", 3), ("broken", 4), ("empty", 5)], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩),
     (1, ⟨.file, 0, 0, 0, .file [104, 105], ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, []⟩),
     (2, ⟨.dir, 0x01ED, 0, 0, .dir (some 0) [], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩),
     (3, ⟨.symlink, 0x01FF, 0, 0, .symlink "/f", ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩),
     (4, ⟨.symlink, 0x01FF, 0, 0, .symlink "/gone", ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩),
     (5, ⟨.file, 0x01A4, 0, 0, .file [], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩)] }

def noPermWorld : World := { fixtureWorld with fs := noPermFS }

def sgidFS : FSState :=
  { fixtureFS with inodes :=
    [(0, ⟨.dir, 0x01ED, 0, 0, .dir (some 0) [("f", 1), ("d", 2), ("link", 3), ("broken", 4), ("empty", 5)], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩),
     (1, ⟨.file, 0x0400, 0, 0, .file [104, 105], ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, []⟩),
     (2, ⟨.dir, 0x01ED, 0, 0, .dir (some 0) [], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩),
     (3, ⟨.symlink, 0x01FF, 0, 0, .symlink "/f", ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩),
     (4, ⟨.symlink, 0x01FF, 0, 0, .symlink "/gone", ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩),
     (5, ⟨.file, 0x01A4, 0, 0, .file [], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩)] }

def sgidWorld : World := { fixtureWorld with fs := sgidFS }

#guard statusOf noPermWorld "[[ -x /f ]]" == some 1
#guard statusOf noPermWorld "[[ -e /f ]]" == some 0
#guard statusOf noPermWorld "[[ -r /f ]]" == some 0
#guard statusOf noPermWorld "[[ -s /f ]]" == some 0
#guard statusOf sgidWorld "[[ -g /f ]]" == some 0
#guard statusOf sgidWorld "[[ -u /f ]]" == some 1
