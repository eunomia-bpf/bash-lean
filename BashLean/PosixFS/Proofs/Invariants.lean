-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Proofs.Invariants.Locks
import BashLean.PosixFS.Proofs.Invariants.Rename
import BashLean.PosixFS.Proofs.Invariants.Ops

/-!
# Structural Invariant Preservation for v2.1 `evalOp` and `StepPosix`

Modular umbrella re-exporting:
- `BashLean.PosixFS.Proofs.Invariants.Locks` — lock-table splitting, `close`, and `closeCloexecFds` preservation
- `BashLean.PosixFS.Proofs.Invariants.Rename` — pigeonhole fuel-stability, `renameDir_wf`, and `exchangeDir_wf`
- `BashLean.PosixFS.Proofs.Invariants.Ops` — per-operation preservation, `evalOp_preserves_wf`, and `stepPosix_preserves_wf`
-/
