-- AX02: the same false statement postulated as an axiom, and a theorem resting on it. The audit must refuse both.
import RltKf004.Audit
namespace RLT.KF004
axiom flat_map_increasing : ∀ x y : ℝ, 0 ≤ x → x < y → (0 : ℝ) * x / (0 + x) < 0 * y / (0 + y)
theorem ax02 : False := ncE06_flat_map flat_map_increasing
end RLT.KF004
#kf_audit_h
