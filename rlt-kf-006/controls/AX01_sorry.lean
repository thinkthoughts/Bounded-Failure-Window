-- AX01: a FALSE statement (NC-J03) admitted with `sorry`. Lean accepts it with a warning; the audit must refuse it.
import RltKf006.Audit
namespace RLT.KF006
theorem ax01 : failureSet (Set.Ico 0 1) (fun θ : ℝ => 1 - θ) (1 / 2) = Set.Ioo 0 (1 / 2) := sorry
end RLT.KF006
#kf_audit_j
