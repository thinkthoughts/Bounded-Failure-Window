/- FS-01, second kind: FAILED SCRIPT, TRUE STATEMENT.
The statement is KF-T1, proved in RltKf001/NormalForm.lean. `ring` alone cannot prove it, because the
positivity hypotheses are never used. Lean must reject this file; the rejection says nothing about the statement. -/
import RltKf001.NormalForm
open RLT.KF001
theorem fs01 {lam Sig Pi G : ℝ} (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) (hG : 0 ≤ G) :
    variance lam Sig Pi G / floorVar lam Sig = V (nu lam Sig Pi) (q lam Sig Pi G) := by
  unfold variance floorVar V nu q
  ring_nf
  rfl
