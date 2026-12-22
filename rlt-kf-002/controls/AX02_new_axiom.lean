-- AX-T02: the false maximum value (NC-T17) postulated as an axiom. The audit must refuse it.
import RltKf002.Audit
namespace RLT.KF002
axiom wrong_peak : ∀ lam : ℝ, 0 < lam → errP lam 1 1 (1 / lam) = 1 * 1 / (1 + 1)
theorem axt02 : errP 2 1 1 (1 / 2) = 1 * 1 / (1 + 1) := wrong_peak 2 two_pos
end RLT.KF002
#kf_audit_t
