-- AX01: the FALSE formula D/a (NC-D02) admitted with `sorry`. Lean accepts it with a warning; the audit must refuse it.
import RltKf001D.Audit
namespace RLT.KF001D
theorem ax01 : Controls.IsStationaryVariance fun lam Sig Pi G => (G ^ 2 / Pi + 2 * Sig) / (lam + G) := sorry
end RLT.KF001D
#kf_audit_d
