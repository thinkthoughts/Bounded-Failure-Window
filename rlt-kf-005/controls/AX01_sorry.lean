-- AX01: a FALSE statement (NC-I05) admitted with `sorry`. Lean accepts it with a warning; the audit must refuse it.
import RltKf005.Audit
namespace RLT.KF005
theorem ax01 : -impulse = impulse := sorry
end RLT.KF005
#kf_audit_i
