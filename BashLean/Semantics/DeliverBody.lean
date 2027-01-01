import BashLean.Semantics.RedirectionExecution

/-!
# Execution-level facts for `deliverBody`

`deliverBody` (`BashLean.Semantics.Redirection`) delivers a heredoc or
here-string body on a fresh pipe: write the body to the write end,
close the write end, `dup2` the read end onto the target, and close
the read end unless it already is the target. This module proves what
a successful delivery leaves in the descriptor table, using only the
generic `BashLean/OS` and `PosixFS` semantics — the same bridges the
`close` and `open` steps use (`runOp_close_open`, `runOp_dup2_replace`
and `runOp_dup2_self`).

Two cases arise. When the pipe returns a read end distinct from the
target and from the write end, the target acquires the read end's
open file description with a cleared CLOEXEC bit, and both original
pipe ends are closed. When the pipe returns the target itself as its
read end, the duplication is a self-duplication, the read end stays
open on the target, and only the write end is closed. The write is
assumed successful at the `writeAll` level, with the pipe layer's
preservation of the process id, open-file table and inodes taken as
hypotheses; the pipe-write details are not re-derived here.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS BashLean.PosixFS

/-- A successful `deliverBody` whose read end is distinct from the
target unfolds to write, close the write end, duplicate the read end
onto the target, and close the read end. -/
theorem deliverBody_distinct_eq {w : World} {bytes : List UInt8}
    {dst readFd writeFd : Fd} {w' : World}
    (hpipe : w.makePipe false false = (.ok (readFd, writeFd), w'))
    (hnd : readFd ≠ dst) :
    deliverBody w bytes dst =
      andThen (andThen (andThen (writeAll w' writeFd bytes)
          (runOp · (.close writeFd))) (runOp · (.dup2 readFd dst)))
        (runOp · (.close readFd)) := by
  simp [deliverBody, hpipe, beq_false_of_ne hnd]

/-- A successful `deliverBody` whose read end is the target unfolds
to write, close the write end, and duplicate the read end onto the
target, with no final close. -/
theorem deliverBody_self_eq {w : World} {bytes : List UInt8}
    {dst readFd writeFd : Fd} {w' : World}
    (hpipe : w.makePipe false false = (.ok (readFd, writeFd), w'))
    (hdst : readFd = dst) :
    deliverBody w bytes dst =
      andThen (andThen (writeAll w' writeFd bytes) (runOp · (.close writeFd)))
        (runOp · (.dup2 readFd dst)) := by
  simp [deliverBody, hpipe, hdst]

/-- A successful `deliverBody` whose read end is distinct from the
target and from the write end: the write end is closed, the read end
is duplicated onto the target and closed, so the target holds the
read end's open file description with a cleared CLOEXEC bit and both
original pipe ends are absent. The process table differs only by the
two erasures and the install; the process id, open-file table and
inodes are unchanged from the post-pipe world. -/
theorem deliverBody_distinct {w : World} {bytes : List UInt8}
    {dst readFd writeFd : Fd} {wPipe wWrote : World}
    {p : ProcState} {rentry wentry : FdEntry}
    (hpipe : w.makePipe false false = (.ok (readFd, writeFd), wPipe))
    (hwrite : writeAll wPipe writeFd bytes = (.ok (), wWrote))
    (hpipePid : wPipe.pid = w.pid)
    (hwritePid : wWrote.pid = wPipe.pid)
    (hwoff : wWrote.fs.openFiles = wPipe.fs.openFiles)
    (hwin : wWrote.fs.inodes = wPipe.fs.inodes)
    (hp1 : wWrote.fs.procs.get wWrote.pid = some p)
    (hw : p.fds.get writeFd = some wentry)
    (hr : p.fds.get readFd = some rentry)
    (hnd : readFd ≠ dst) (hrw : readFd ≠ writeFd) (hwd : writeFd ≠ dst) :
    ∃ after : World, deliverBody w bytes dst = (.ok (), after) ∧
      after.pid = w.pid ∧
      after.fs.procs.get after.pid =
        some { p with fds := (p.fds.erase writeFd).set dst ⟨rentry.ofd, false⟩ |>.erase readFd } ∧
      after.fs.openFiles = wPipe.fs.openFiles ∧
      after.fs.inodes = wPipe.fs.inodes ∧
      after.fdEntry dst = some ⟨rentry.ofd, false⟩ ∧
      after.fdEntry readFd = none ∧
      after.fdEntry writeFd = none := by
  obtain ⟨wClosed, hcloseW, hpidW, hprocsW, _, hofW, hinW⟩ :=
    runOp_close_open hp1 hw
  have hpClosed : wClosed.fs.procs.get wClosed.pid =
      some { p with fds := p.fds.erase writeFd } := by
    rw [hpidW, hprocsW]; exact AssocMap.get_set_eq _ _ _
  have hsrcR : (p.fds.erase writeFd).get readFd = some rentry := by
    rw [AssocMap.get_erase_ne _ hrw, hr]
  obtain ⟨wWired, hdup, _, hpidD, hprocsD, hofD, hinD⟩ :=
    runOp_dup2_replace hpClosed hsrcR hnd
  have hpWired : wWired.fs.procs.get wWired.pid =
      some { p with fds := (p.fds.erase writeFd).set dst ⟨rentry.ofd, false⟩ } := by
    rw [hpidD, hprocsD]; exact AssocMap.get_set_eq _ _ _
  have hsrcR2 : ((p.fds.erase writeFd).set dst ⟨rentry.ofd, false⟩).get readFd =
      some rentry := by
    rw [AssocMap.get_set_ne _ _ hnd, AssocMap.get_erase_ne _ hrw, hr]
  obtain ⟨after, hcloseR, hpidR, hprocsR, hfR, hofR, hinR⟩ :=
    runOp_close_open hpWired hsrcR2
  have hafter : after.fs.procs.get after.pid =
      some { p with fds := (p.fds.erase writeFd).set dst ⟨rentry.ofd, false⟩ |>.erase readFd } := by
    rw [hpidR, hprocsR]; exact AssocMap.get_set_eq _ _ _
  refine ⟨after, ?_, hpidR.trans (hpidD.trans (hpidW.trans (hwritePid.trans hpipePid))),
    hafter, hofR.trans (hofD.trans (hofW.trans hwoff)), hinR.trans (hinD.trans (hinW.trans hwin)),
    ?_, hfR, ?_⟩
  · rw [deliverBody_distinct_eq hpipe hnd, hwrite]
    simp only [andThen, hcloseW, hdup]
    exact hcloseR
  · rw [World.fdEntry, hafter]
    show (((p.fds.erase writeFd).set dst ⟨rentry.ofd, false⟩).erase readFd).get dst =
      some ⟨rentry.ofd, false⟩
    rw [AssocMap.get_erase_ne _ (Ne.symm hnd), AssocMap.get_set_eq]
  · rw [World.fdEntry, hafter]
    show (((p.fds.erase writeFd).set dst ⟨rentry.ofd, false⟩).erase readFd).get writeFd = none
    rw [AssocMap.get_erase_ne _ (Ne.symm hrw), AssocMap.get_set_ne _ _ hwd,
      AssocMap.get_erase_eq]

/-- A successful `deliverBody` whose read end is the target itself:
the duplication is a self-duplication and the read end stays open on
the target, while the write end is closed. The process table differs
only by the write-end erasure; the process id, open-file table and
inodes are unchanged from the post-pipe world. -/
theorem deliverBody_self {w : World} {bytes : List UInt8}
    {dst readFd writeFd : Fd} {wPipe wWrote : World}
    {p : ProcState} {rentry wentry : FdEntry}
    (hpipe : w.makePipe false false = (.ok (readFd, writeFd), wPipe))
    (hwrite : writeAll wPipe writeFd bytes = (.ok (), wWrote))
    (hpipePid : wPipe.pid = w.pid)
    (hwritePid : wWrote.pid = wPipe.pid)
    (hwoff : wWrote.fs.openFiles = wPipe.fs.openFiles)
    (hwin : wWrote.fs.inodes = wPipe.fs.inodes)
    (hp1 : wWrote.fs.procs.get wWrote.pid = some p)
    (hw : p.fds.get writeFd = some wentry)
    (hr : p.fds.get readFd = some rentry)
    (hdst : readFd = dst) (hrw : readFd ≠ writeFd) :
    ∃ after : World, deliverBody w bytes dst = (.ok (), after) ∧
      after.pid = w.pid ∧
      after.fs.procs.get after.pid = some { p with fds := p.fds.erase writeFd } ∧
      after.fs.openFiles = wPipe.fs.openFiles ∧
      after.fs.inodes = wPipe.fs.inodes ∧
      after.fdEntry dst = some rentry ∧
      after.fdEntry writeFd = none := by
  subst hdst
  obtain ⟨wClosed, hcloseW, hpidW, hprocsW, hfW, hofW, hinW⟩ :=
    runOp_close_open hp1 hw
  have hpClosed : wClosed.fs.procs.get wClosed.pid =
      some { p with fds := p.fds.erase writeFd } := by
    rw [hpidW, hprocsW]; exact AssocMap.get_set_eq _ _ _
  have hsrc : (p.fds.erase writeFd).get readFd = some rentry := by
    rw [AssocMap.get_erase_ne _ hrw, hr]
  have hself : runOp wClosed (.dup2 readFd readFd) = (.ok (), wClosed) := by
    have hdstEntry : ({ p with fds := p.fds.erase writeFd } : ProcState).fds.get readFd =
        some rentry := hsrc
    exact runOp_dup2_self hpClosed hdstEntry
  refine ⟨wClosed, ?_, hpidW.trans (hwritePid.trans hpipePid), hpClosed,
    hofW.trans hwoff, hinW.trans hwin, ?_, hfW⟩
  · rw [deliverBody_self_eq hpipe rfl, hwrite]
    simp only [andThen, hcloseW]
    exact hself
  · rw [World.fdEntry, hpClosed]
    show (p.fds.erase writeFd).get readFd = some rentry
    exact hsrc

end BashLean.Semantics
