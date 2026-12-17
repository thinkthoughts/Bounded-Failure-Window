/- AX-02, third kind: INADMISSIBLE ROUTE. Lean accepts this file without a warning. The axiom audit must refuse it. -/
import RltKf001.Audit
open RLT.KF001
namespace RLT.KF001
axiom crossing_at_one (n x : ℝ) : 1 < V n x ↔ 1 < x
theorem ax02 : (1 : ℝ) < V 1 (3 / 2) := (crossing_at_one _ _).2 (by norm_num)
end RLT.KF001
#kf_audit
