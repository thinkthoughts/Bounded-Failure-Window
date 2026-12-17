/-
RLT-KF-001B negative controls, first kind: FALSE STATEMENTS.

Each theorem refutes an altered version of a KF statement by an explicit counterexample, so the
altered version is known to be false, whatever proof script is tried. Scripts that fail, or that
pass by an inadmissible route, are the second and third kinds and live in ../controls/.

NC-01 to NC-08 change a coefficient, a threshold or a strictness.
NC-09 to NC-13 remove one positivity hypothesis. NC-13 depends on Lean's convention `a / 0 = 0`
and is marked; every other counterexample has nonzero denominators.
-/
import RltKf001.NormalForm

namespace RLT.KF001.Controls

open RLT.KF001

/-! ### Wrong coefficients -/

/-- NC-01. Numerator coefficient `νq²/2` for `νq²/4`. At `λ=Σ=Π=G=1`: `3/4` against `1`. -/
theorem nc01_numerator_coefficient :
    ¬ ∀ lam Sig Pi G : ℝ, 0 < lam → 0 < Sig → 0 < Pi → 0 ≤ G →
      variance lam Sig Pi G / floorVar lam Sig =
        (1 + nu lam Sig Pi * q lam Sig Pi G ^ 2 / 2) / (1 + nu lam Sig Pi * q lam Sig Pi G / 2) := by
  intro h
  have := h 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [variance, floorVar, nu, q] at this

/-- NC-02. Denominator coefficient `νq/4` for `νq/2`. At `λ=Σ=Π=G=1`: `3/4` against `1`. -/
theorem nc02_denominator_coefficient :
    ¬ ∀ lam Sig Pi G : ℝ, 0 < lam → 0 < Sig → 0 < Pi → 0 ≤ G →
      variance lam Sig Pi G / floorVar lam Sig =
        (1 + nu lam Sig Pi * q lam Sig Pi G ^ 2 / 4) / (1 + nu lam Sig Pi * q lam Sig Pi G / 4) := by
  intro h
  have := h 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [variance, floorVar, nu, q] at this

/-- NC-03. `ν = ΣΠ/λ²`, without the factor 2. At `λ=Σ=Π=G=1`: `3/4` against `5/6`. -/
theorem nc03_nu_factor :
    ¬ ∀ lam Sig Pi G : ℝ, 0 < lam → 0 < Sig → 0 < Pi → 0 ≤ G →
      variance lam Sig Pi G / floorVar lam Sig = V (Sig * Pi / lam ^ 2) (q lam Sig Pi G) := by
  intro h
  have := h 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [variance, floorVar, V, q] at this

/-- NC-04. Excess denominator `2 + 2νq` for `4 + 2νq`. At `ν=1, q=1`: `-1/6` against `-1/4`. -/
theorem nc04_excess_denominator :
    ¬ ∀ n x : ℝ, 0 < n → 0 ≤ x → V n x - 1 = n * x * (x - 2) / (2 + 2 * n * x) := by
  intro h
  have := h 1 1 (by norm_num) (by norm_num)
  norm_num [V] at this

/-! ### Changed crossing threshold and strictness -/

/-- NC-05. Threshold 1 for 2. At `ν=1, q=3/2` the surface is `25/28 < 1`. -/
theorem nc05_threshold_one : ¬ ∀ n x : ℝ, 0 < n → 0 ≤ x → (1 < V n x ↔ 1 < x) := by
  intro h
  have := (h 1 (3 / 2) (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [V] at this

/-- NC-06. Threshold 3 for 2. At `ν=1, q=5/2` the surface is `41/36 > 1`. -/
theorem nc06_threshold_three : ¬ ∀ n x : ℝ, 0 < n → 0 ≤ x → (1 < V n x ↔ 3 < x) := by
  intro h
  have := (h 1 (5 / 2) (by norm_num) (by norm_num)).1 (by norm_num [V])
  norm_num at this

/-- NC-07. `q ≥ 2` for `q > 2`. At the boundary `q=2` the surface equals 1. -/
theorem nc07_closed_threshold : ¬ ∀ n x : ℝ, 0 < n → 0 ≤ x → (1 < V n x ↔ 2 ≤ x) := by
  intro h
  have := (h 1 2 (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [V] at this

/-- NC-08. Both sides weakened: `𝒱 ≥ 1 ↔ q ≥ 2`. The boundary `q=0` is also at the floor. -/
theorem nc08_weak_both_sides : ¬ ∀ n x : ℝ, 0 < n → 0 ≤ x → (1 ≤ V n x ↔ 2 ≤ x) := by
  intro h
  have := (h 1 0 (by norm_num) (by norm_num)).1 (by norm_num [V])
  norm_num at this

/-! ### Missing positivity -/

/-- NC-09. `ν > 0` weakened to `ν ≥ 0`. At `ν=0` the surface is 1 for every `q`. -/
theorem nc09_nu_zero : ¬ ∀ n x : ℝ, 0 ≤ n → 0 ≤ x → (1 < V n x ↔ 2 < x) := by
  intro h
  have := (h 0 3 (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [V] at this

/-- NC-10. `ν > 0` dropped, with the surface denominator still positive. At `ν=-1, q=1` the
surface is `3/2 > 1` although `q < 2`. -/
theorem nc10_nu_negative :
    ¬ ∀ n x : ℝ, 0 < 1 + n * x / 2 → 0 ≤ x → (1 < V n x ↔ 2 < x) := by
  intro h
  have := (h (-1) 1 (by norm_num) (by norm_num)).1 (by norm_num [V])
  norm_num at this

/-- NC-11. `G ≥ 0` replaced by the weaker `λ + G > 0`. At `λ=Σ=Π=1, G=-1/2` the variance
expression is `9/4 > 1 = F` although `q = -1/2 < 2`. -/
theorem nc11_gain_sign :
    ¬ ∀ lam Sig Pi G : ℝ, 0 < lam → 0 < Sig → 0 < Pi → 0 < lam + G →
      (floorVar lam Sig < variance lam Sig Pi G ↔ 2 < q lam Sig Pi G) := by
  intro h
  have := (h 1 1 1 (-1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (by norm_num [variance, floorVar])
  norm_num [floorVar, q] at this

/-- Companion of NC-11: the exact condition on the wider domain `λ + G > 0`. Negative gain also
raises the variance expression above the floor, so `G ≥ 0` is a hypothesis Corollary 3.3 needs. -/
theorem floor_lt_variance_iff_of_den_pos {lam Sig Pi G : ℝ} (hl : 0 < lam) (hS : 0 < Sig)
    (hP : 0 < Pi) (hd : 0 < lam + G) :
    floorVar lam Sig < variance lam Sig Pi G ↔ G < 0 ∨ 2 * floorVar lam Sig * Pi < G := by
  rcases le_or_gt 0 G with hG | hG
  · rw [floor_lt_variance_iff_gain hl hS hP hG]
    simp [not_lt.mpr hG]
  · simp only [hG, true_or, iff_true]
    unfold floorVar variance
    rw [div_lt_div_iff₀ hl hd]
    have h1 : 0 < G ^ 2 / (2 * Pi) := by have := hG.ne; positivity
    nlinarith [mul_neg_of_pos_of_neg hS hG, mul_pos h1 hl]

/-- NC-12. `λ > 0` dropped, with `λ + G > 0` kept. At `λ=-1, Σ=Π=1, G=2` the variance expression
is `3 > -1 = F` although `q = -2 < 2`; a negative `F` is no variance at all. -/
theorem nc12_lambda_sign :
    ¬ ∀ lam Sig Pi G : ℝ, lam ≠ 0 → 0 < Sig → 0 < Pi → 0 ≤ G → 0 < lam + G →
      (floorVar lam Sig < variance lam Sig Pi G ↔ 2 < q lam Sig Pi G) := by
  intro h
  have := (h (-1) 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (by norm_num [variance, floorVar])
  norm_num [floorVar, q] at this

/-- NC-13. `Π > 0` weakened to `Π ≥ 0` in the normal form. CONVENTION-DEPENDENT: at `Π=0` the
source's `G²/(2Π)` and `q` are undefined; Lean reads them as 0 and the identity gives `1/2 = 1`. -/
theorem nc13_precision_zero :
    ¬ ∀ lam Sig Pi G : ℝ, 0 < lam → 0 < Sig → 0 ≤ Pi → 0 ≤ G →
      variance lam Sig Pi G / floorVar lam Sig = V (nu lam Sig Pi) (q lam Sig Pi G) := by
  intro h
  have := h 1 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [variance, floorVar, nu, q, V] at this

end RLT.KF001.Controls
