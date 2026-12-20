-- AX-C02: the false envelope identity (NC-C08) postulated as an axiom. The 001C audit must refuse it.
import RltKf001C.Audit
namespace RLT.KF001C
axiom envelope_one_minus : ∀ n : ℝ, 0 < n → RLT.KF001.V n (qStar n) = 1 - qStar n
theorem axc02 : RLT.KF001.V 3 (qStar 3) = 1 - qStar 3 := envelope_one_minus 3 (by norm_num)
end RLT.KF001C
#kf_audit_c
