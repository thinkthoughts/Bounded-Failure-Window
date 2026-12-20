/-
RLT-KF-001C CHALLENGE-WRONG: a control. The envelope identity with 1 − q⋆ for q⋆, under the proved theorem's
name, on the same definitions as ChallengeC.lean. The statement is false (ncC08_envelope_one_minus). A checker must
report that RltKf001C proves something else.
-/
import RltKf001.NormalForm

namespace RLT.KF001C
open RLT.KF001 Set Filter Topology
noncomputable def dVdq (n x : ℝ) : ℝ := n * (n * x ^ 2 + 4 * x - 4) / (2 * (n * x + 2) ^ 2)

noncomputable def dVdnu (n x : ℝ) : ℝ := x * (x - 2) / (n * x + 2) ^ 2

noncomputable def qStar (n : ℝ) : ℝ := 2 / (1 + Real.sqrt (1 + n))

noncomputable def sigStar (lam Sig Pi : ℝ) : ℝ := 2 * Sig / (lam + Real.sqrt (lam ^ 2 + 2 * Sig * Pi))

noncomputable def gStar (lam Sig Pi : ℝ) : ℝ := -lam + Real.sqrt (lam ^ 2 + 2 * Sig * Pi)

noncomputable def dVardG (lam Sig Pi G : ℝ) : ℝ :=
  (G ^ 2 + 2 * lam * G - 2 * Sig * Pi) / (2 * Pi * (lam + G) ^ 2)

theorem V_qStar {n : ℝ} (hn : 0 ≤ n) : V n (qStar n) = 1 - qStar n := sorry

end RLT.KF001C
