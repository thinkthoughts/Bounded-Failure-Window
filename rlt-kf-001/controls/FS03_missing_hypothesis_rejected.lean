/- FS-03, second kind: FAILED SCRIPT, FALSE STATEMENT.
KF-T4 stated without `0 ≤ G`, with the KF-T4 proof. Lean must reject it. Falsity is established
separately, by nc11_gain_sign. -/
import RltKf001.NormalForm
open RLT.KF001
theorem fs03 {lam Sig Pi G : ℝ} (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) :
    floorVar lam Sig < variance lam Sig Pi G ↔ 2 < q lam Sig Pi G :=
  floor_lt_variance_iff_q hl hS hP (by positivity)
