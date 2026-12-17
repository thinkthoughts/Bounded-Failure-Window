/- FS-02, second kind: FAILED SCRIPT, FALSE STATEMENT.
The KF-T3 proof of threshold 2 offered for threshold 1. Lean must reject it. Falsity is established
separately, by nc05_threshold_one; this rejection alone would not establish it. -/
import RltKf001.NormalForm
open RLT.KF001
theorem fs02 {n x : ℝ} (hn : 0 < n) (hx : 0 ≤ x) : 1 < V n x ↔ 1 < x :=
  one_lt_V_iff hn hx
