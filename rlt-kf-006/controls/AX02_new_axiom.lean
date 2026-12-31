-- AX02: the same false statement postulated as an axiom, and a theorem resting on it. The audit must refuse both.
import RltKf006.Audit
namespace RLT.KF006
axiom open_left_end : failureSet (Set.Ico 0 1) (fun θ : ℝ => 1 - θ) (1 / 2) = Set.Ioo 0 (1 / 2)
theorem ax02 : False := ncJ03_left_end.2.2.2 _ open_left_end
end RLT.KF006
#kf_audit_j
