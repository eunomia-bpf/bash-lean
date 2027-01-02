import BashLean.Semantics.Pwd

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

/-- `dirName?` returns the first entry naming `child`: the name
it returns is an entry of the table whose value is `child`. -/
theorem dirName?_some {entries : AssocMap String InodeId} {child : InodeId}
    {name : String} (h : dirName? entries child = some name) :
    ∃ v ∈ entries, v.1 = name ∧ v.2 = child := by
  induction entries with
  | nil => simp [dirName?] at h
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [dirName?] at h
    by_cases hv : v == child
    · rw [if_pos hv] at h
      exact ⟨(k, v), List.mem_cons_self, Option.some.inj h, beq_iff_eq.mp hv⟩
    · rw [if_neg hv] at h
      obtain ⟨v', hv', hname, hchild⟩ := ih h
      exact ⟨v', List.mem_cons_of_mem _ hv', hname, hchild⟩

/-- `dirName?` returns `none` when no entry names `child`. -/
theorem dirName?_none_iff {entries : AssocMap String InodeId} {child : InodeId} :
    dirName? entries child = none ↔
      ∀ v ∈ entries, v.2 ≠ child := by
  induction entries with
  | nil => simp [dirName?]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [dirName?]
    constructor
    · intro h w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · intro hv
        rw [if_pos (beq_iff_eq.mpr hv)] at h
        cases h
      · by_cases hv : v == child
        · rw [if_pos hv] at h
          cases h
        · rw [if_neg hv] at h
          exact ih.mp h w hw
    · intro hall
      have hv : ¬ (v == child) := fun hb => hall (k, v) List.mem_cons_self (beq_iff_eq.mp hb)
      rw [if_neg hv]
      exact ih.mpr (fun w hw => hall w (List.mem_cons_of_mem _ hw))

/-- The root directory of the initial filesystem is `/`. -/
theorem cwdName_root : cwdName FSState.init 0 = some "/" := by
  decide

/-- A missing inode has no path. -/
theorem cwdName_missing (ino : InodeId) (h : ino ≠ 0) :
    cwdName FSState.init ino = none := by
  have hget : FSState.init.inodes.get ino = none := by
    simp [FSState.init, AssocMap.get, Ne.symm h]
  unfold cwdName cwdPath
  rw [show List.length FSState.init.inodes = 1 from rfl]
  simp [hget]

/-- Option parsing: `-L`/`-P` clusters and `--` are accepted,
an unknown option reports `bad`, and non-option arguments
(including a lone `-`) are ignored. -/
theorem parsePwdArgs_cases :
    parsePwdArgs [] = .ok ∧
      parsePwdArgs ["-L"] = .ok ∧
      parsePwdArgs ["-PL"] = .ok ∧
      parsePwdArgs ["--"] = .ok ∧
      parsePwdArgs ["--", "-x"] = .ok ∧
      parsePwdArgs ["-x"] = .bad ∧
      parsePwdArgs ["-w"] = .bad ∧
      parsePwdArgs ["x"] = .ok ∧
      parsePwdArgs ["-"] = .ok ∧
      parsePwdArgs ["-L", "extra"] = .ok := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [parsePwdArgs, isPwdCluster]

/-- `runPwd` writes the named `cwd` path through `writeAll`:
success reports `0`, a failed write reports `1`. -/
theorem runPwd_ok {w w' : World} {args : List String}
    {p : ProcState} {path : String}
    (hopt : parsePwdArgs args = .ok)
    (hproc : lookupProc w.fs w.pid = .ok p)
    (hpath : cwdName w.fs p.cwd = some path)
    (h : writeAll w 1 ((path.toList.flatMap String.utf8EncodeChar) ++ [10]) =
        (.ok (), w')) :
    runPwd w args = some (0, w') := by
  simp [runPwd, hopt, hproc, hpath, h]

theorem runPwd_error {w w' : World} {args : List String}
    {p : ProcState} {path : String} {e : Errno}
    (hopt : parsePwdArgs args = .ok)
    (hproc : lookupProc w.fs w.pid = .ok p)
    (hpath : cwdName w.fs p.cwd = some path)
    (h : writeAll w 1 ((path.toList.flatMap String.utf8EncodeChar) ++ [10]) =
        (.error e, w')) :
    runPwd w args = some (1, w') := by
  simp [runPwd, hopt, hproc, hpath, h]

/-- A bad option reports `2` and keeps the world. -/
theorem runPwd_bad {w : World} {args : List String}
    (hopt : parsePwdArgs args = .bad) :
    runPwd w args = some (2, w) := by
  simp [runPwd, hopt]

end BashLean.Semantics
