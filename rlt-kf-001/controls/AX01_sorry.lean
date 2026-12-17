/- AX-01, third kind: INADMISSIBLE ROUTE. Lean accepts this file with a warning. The axiom audit must refuse it. -/
import RltKf001.Audit
open RLT.KF001
namespace RLT.KF001
theorem ax01 (n x : ℝ) : 1 < V n x ↔ 1 < x := by sorry
end RLT.KF001
#kf_audit
