-- AX-T01: a statement admitted with `sorry`. Lean accepts it with a warning; the audit must refuse it.
import RltKf002.Audit
namespace RLT.KF002
theorem axt01 : ∀ lam : ℝ, 0 < lam → errP lam 1 1 (1 / lam) = 1 * 1 / (1 + 1) := sorry
end RLT.KF002
#kf_audit_t
