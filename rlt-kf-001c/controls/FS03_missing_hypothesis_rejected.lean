-- FS-C03: KF-CS3 without q ≥ 0, which is FALSE (NC-C14). The registered proof cannot be applied without it.
import RltKf001C.Envelope
open RLT.KF001 RLT.KF001C
theorem fs03 {n x : ℝ} (hn : 0 < n) : dVdq n x = 0 ↔ x = qStar n := dVdq_eq_zero_iff hn (by positivity)
