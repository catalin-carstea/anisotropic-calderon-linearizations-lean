module

public import Proof.LocalCalderon.Thm21LeavesMag
public import Proof.LocalCalderon.Thm21LeavesRadius
public import Proof.LocalCalderon.Thm21LeavesPoly
public import Proof.LocalCalderon.Thm21LeavesCubic
public import Proof.LocalCalderon.Thm21LeavesConn

/-! Five independent leaf lemmas of the Theorem 2.1 design (task `thm21-leaves`).  The
statements are verbatim those of `design/thm21/Thm21.lean`; each lives in its own module:

* `LocalCalderon.Thm21.magOp_app_eq`        -- `Thm21LeavesMag`
* `LocalCalderon.Thm21.radius_profile`      -- `Thm21LeavesRadius` (with `wS`, `rS`)
* `LocalCalderon.Thm21.polynomial_test`     -- `Thm21LeavesPoly`
* `LocalCalderon.Thm21.lem_cubic_core`      -- `Thm21LeavesCubic`
* `LocalCalderon.Thm21.connection_zero`     -- `Thm21LeavesConn` -/
