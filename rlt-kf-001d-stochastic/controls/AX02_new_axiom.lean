-- AX02: the same false statement postulated as an axiom, and a theorem resting on it. The audit must refuse both.
import RltKf001D.Audit
namespace RLT.KF001D
axiom wrong_formula : Controls.IsStationaryVariance fun lam Sig Pi G => (G ^ 2 / Pi + 2 * Sig) / (lam + G)
theorem ax02 : False := Controls.ncD02_factor_two wrong_formula
end RLT.KF001D
#kf_audit_d
