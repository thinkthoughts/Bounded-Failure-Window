-- AX01: a FALSE statement (NC-E06) admitted with `sorry`. Lean accepts it with a warning; the audit must refuse it.
import RltKf004.Audit
namespace RLT.KF004
theorem ax01 : ∀ x y : ℝ, 0 ≤ x → x < y → (0 : ℝ) * x / (0 + x) < 0 * y / (0 + y) := sorry
end RLT.KF004
#kf_audit_h
