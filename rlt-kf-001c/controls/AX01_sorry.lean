-- AX-C01: a statement admitted with `sorry`. Lean accepts it with a warning; the 001C audit must refuse it.
import RltKf001C.Audit
namespace RLT.KF001C
theorem axc01 : ∀ n : ℝ, 0 < n → RLT.KF001.V n (qStar n) = 1 - qStar n := sorry
end RLT.KF001C
#kf_audit_c
