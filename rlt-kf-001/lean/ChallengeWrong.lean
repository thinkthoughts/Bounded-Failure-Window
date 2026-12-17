/-
RLT-KF-001 CHALLENGE-WRONG: a control. The crossing threshold is 1 instead of 2, under the proved theorem's
name. The statement is false (nc05_threshold_one). A checker must report that RltKf001 proves something else.
-/
import Mathlib.Tactic

namespace RLT.KF001

noncomputable def V (n x : ℝ) : ℝ := (1 + n * x ^ 2 / 4) / (1 + n * x / 2)

theorem one_lt_V_iff {n x : ℝ} (hn : 0 < n) (hx : 0 ≤ x) : 1 < V n x ↔ 1 < x := sorry

end RLT.KF001
