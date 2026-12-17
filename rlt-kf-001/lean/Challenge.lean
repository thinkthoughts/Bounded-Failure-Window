/-
RLT-KF-001 CHALLENGE: the registered statements, written from the thesis text and admitted with `sorry`.
This file proves nothing. It repeats the five definitions and the target statements so that a reader can
compare one short page with chapter 3, and so that a checker can compare it with what RltKf001 proves.
-/
import Mathlib.Tactic

namespace RLT.KF001

noncomputable def floorVar (lam Sig : ℝ) : ℝ := Sig / lam
noncomputable def variance (lam Sig Pi G : ℝ) : ℝ := (Sig + G ^ 2 / (2 * Pi)) / (lam + G)
noncomputable def nu (lam Sig Pi : ℝ) : ℝ := 2 * floorVar lam Sig * Pi / lam
noncomputable def q (lam Sig Pi G : ℝ) : ℝ := G / (floorVar lam Sig * Pi)
noncomputable def V (n x : ℝ) : ℝ := (1 + n * x ^ 2 / 4) / (1 + n * x / 2)

-- Denominators.
theorem variance_den_pos {lam G : ℝ} (hl : 0 < lam) (hG : 0 ≤ G) : 0 < lam + G := sorry
theorem V_den_pos {n x : ℝ} (hn : 0 < n) (hx : 0 ≤ x) : 0 < 1 + n * x / 2 := sorry
theorem excess_den_pos {n x : ℝ} (hn : 0 < n) (hx : 0 ≤ x) : 0 < 4 + 2 * n * x := sorry

-- Theorem 3.2.
theorem normal_form {lam Sig Pi G : ℝ} (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) (hG : 0 ≤ G) :
    variance lam Sig Pi G / floorVar lam Sig = V (nu lam Sig Pi) (q lam Sig Pi G) := sorry

-- Section 3.3, the displayed identity.
theorem excess_identity {n x : ℝ} (hn : 0 < n) (hx : 0 ≤ x) :
    V n x - 1 = n * x * (x - 2) / (4 + 2 * n * x) := sorry

-- Corollary 3.3: on the surface, in the relay's parameters, in dimensional form.
theorem one_lt_V_iff {n x : ℝ} (hn : 0 < n) (hx : 0 ≤ x) : 1 < V n x ↔ 2 < x := sorry
theorem floor_lt_variance_iff_q {lam Sig Pi G : ℝ} (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi)
    (hG : 0 ≤ G) : floorVar lam Sig < variance lam Sig Pi G ↔ 2 < q lam Sig Pi G := sorry
theorem floor_lt_variance_iff_gain {lam Sig Pi G : ℝ} (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi)
    (hG : 0 ≤ G) : floorVar lam Sig < variance lam Sig Pi G ↔ 2 * floorVar lam Sig * Pi < G := sorry

-- Boundary cases.
theorem V_zero (n : ℝ) : V n 0 = 1 := sorry
theorem V_two {n : ℝ} (hn : 0 < n) : V n 2 = 1 := sorry
theorem V_eq_one_iff {n x : ℝ} (hn : 0 < n) (hx : 0 ≤ x) : V n x = 1 ↔ x = 0 ∨ x = 2 := sorry

end RLT.KF001
