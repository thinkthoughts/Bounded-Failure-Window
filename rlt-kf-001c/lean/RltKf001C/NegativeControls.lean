/-
RLT-KF-001C negative controls, first kind: FALSE STATEMENTS (registered in REGISTRATION.md section 5).

Each theorem refutes an altered version of a 001C statement by an explicit point, so the altered version is
false whatever proof is tried. NC-C17 and NC-C18 depend on Lean's convention `a / 0 = 0` and are marked;
every other witness has nonzero denominators. Failed scripts and audit refusals live in ../controls/.
-/
import RltKf001C.Envelope

namespace RLT.KF001C.Controls

open RLT.KF001 RLT.KF001C Set

theorem sqrt_of_eq_sq {a b : ℝ} (hb : 0 ≤ b) (h : a = b ^ 2) : Real.sqrt a = b := by
  rw [h, Real.sqrt_sq hb]

theorem qStar_three : qStar 3 = 2 / 3 := by
  unfold qStar
  rw [sqrt_of_eq_sq (b := 2) (by norm_num) (by norm_num)]
  norm_num

/-! ### Altered derivatives (refuted against the proved derivative by uniqueness of derivatives) -/

/-- NC-C01. `∂𝒱/∂q` without the 2 in the denominator. At `ν = q = 1`: `1/9` against `1/18`. -/
theorem ncC01_dq_factor_two :
    ¬ ∀ n x : ℝ, 0 < n → 0 ≤ x →
      HasDerivAt (fun y => V n y) (n * (n * x ^ 2 + 4 * x - 4) / (n * x + 2) ^ 2) x := by
  intro h
  have := (h 1 1 one_pos zero_le_one).unique (hasDerivAt_V_q one_pos zero_le_one)
  norm_num [dVdq] at this

/-- NC-C02. `∂𝒱/∂q` with `+4` for `−4`. At `ν = q = 1`: `1/2` against `1/18`. -/
theorem ncC02_dq_constant_sign :
    ¬ ∀ n x : ℝ, 0 < n → 0 ≤ x →
      HasDerivAt (fun y => V n y) (n * (n * x ^ 2 + 4 * x + 4) / (2 * (n * x + 2) ^ 2)) x := by
  intro h
  have := (h 1 1 one_pos zero_le_one).unique (hasDerivAt_V_q one_pos zero_le_one)
  norm_num [dVdq] at this

/-- NC-C03. `∂𝒱/∂q` with its sign flipped. At `ν = q = 1`: `−1/18` against `1/18`. -/
theorem ncC03_dq_sign :
    ¬ ∀ n x : ℝ, 0 < n → 0 ≤ x → HasDerivAt (fun y => V n y) (-dVdq n x) x := by
  intro h
  have := (h 1 1 one_pos zero_le_one).unique (hasDerivAt_V_q one_pos zero_le_one)
  norm_num [dVdq] at this

/-- NC-C04. `∂𝒱/∂ν` as `q(2 − q)/(νq + 2)²`. At `ν = q = 1`: `1/9` against `−1/9`. -/
theorem ncC04_dnu_sign :
    ¬ ∀ n x : ℝ, 0 < n → 0 ≤ x → HasDerivAt (fun m => V m x) (x * (2 - x) / (n * x + 2) ^ 2) n := by
  intro h
  have := (h 1 1 one_pos zero_le_one).unique (hasDerivAt_V_nu one_pos zero_le_one)
  norm_num [dVdnu] at this

/-- NC-C05. `∂𝒱/∂ν` as `q(q − 2)/(1 + νq/2)²`, the Task 14 form without its 4. At `ν = q = 1`: `−4/9`. -/
theorem ncC05_dnu_task14_without_four :
    ¬ ∀ n x : ℝ, 0 < n → 0 ≤ x → HasDerivAt (fun m => V m x) (x * (x - 2) / (1 + n * x / 2) ^ 2) n := by
  intro h
  have := (h 1 1 one_pos zero_le_one).unique (hasDerivAt_V_nu one_pos zero_le_one)
  norm_num [dVdnu] at this

/-! ### Altered stationary point and envelope -/

/-- NC-C06. Stationary point `2/(1 + √ν)`. At `ν = 9/16` it is `8/7`, where `∂𝒱/∂q ≠ 0`. -/
theorem ncC06_root_without_one : ¬ ∀ n : ℝ, 0 < n → dVdq n (2 / (1 + Real.sqrt n)) = 0 := by
  intro h
  have := h (9 / 16) (by norm_num)
  rw [sqrt_of_eq_sq (b := 3 / 4) (by norm_num) (by norm_num)] at this
  norm_num [dVdq] at this

/-- NC-C07. Stationary point `(√(1 + ν) − 1)/ν`. At `ν = 3` it is `1/3`, where `∂𝒱/∂q ≠ 0`. -/
theorem ncC07_root_half : ¬ ∀ n : ℝ, 0 < n → dVdq n ((Real.sqrt (1 + n) - 1) / n) = 0 := by
  intro h
  have := h 3 (by norm_num)
  rw [sqrt_of_eq_sq (b := 2) (by norm_num) (by norm_num)] at this
  norm_num [dVdq] at this

/-- NC-C08. Envelope `𝒱(ν, q⋆) = 1 − q⋆`. At `ν = 3`: `2/3` against `1/3`. -/
theorem ncC08_envelope_one_minus : ¬ ∀ n : ℝ, 0 < n → V n (qStar n) = 1 - qStar n := by
  intro h
  have := h 3 (by norm_num)
  rw [V_qStar (by norm_num), qStar_three] at this
  norm_num at this

/-- NC-C09. Envelope `𝒱(ν, q⋆) = q⋆²`. At `ν = 3`: `2/3` against `4/9`. -/
theorem ncC09_envelope_square : ¬ ∀ n : ℝ, 0 < n → V n (qStar n) = qStar n ^ 2 := by
  intro h
  have := h 3 (by norm_num)
  rw [V_qStar (by norm_num), qStar_three] at this
  norm_num at this

/-- NC-C10. The bound `q⋆ < 1/2`. At `ν = 3`, `q⋆ = 2/3`. -/
theorem ncC10_bound_half : ¬ ∀ n : ℝ, 0 < n → qStar n < 1 / 2 := by
  intro h
  have := h 3 (by norm_num)
  rw [qStar_three] at this
  norm_num at this

/-! ### Altered monotonicity -/

/-- NC-C11. Direction swapped: `𝒱` increasing on `[0, q⋆]`. False at `ν = 1`. -/
theorem ncC11_direction : ¬ ∀ n : ℝ, 0 < n → StrictMonoOn (V n) (Icc 0 (qStar n)) := by
  intro h
  have hq := qStar_pos (n := 1) zero_le_one
  have hmem0 : (0 : ℝ) ∈ Icc 0 (qStar 1) := ⟨le_rfl, hq.le⟩
  have hmemq : qStar 1 ∈ Icc 0 (qStar 1) := ⟨hq.le, le_rfl⟩
  have a := h 1 one_pos hmem0 hmemq hq
  have b := V_strictAntiOn one_pos hmem0 hmemq hq
  linarith

/-- NC-C12. No turning point: `𝒱` increasing on `[0, ∞)`. False at `ν = 1`: `𝒱(1, 0) = 1 > 𝒱(1, q⋆)`. -/
theorem ncC12_no_turning_point : ¬ ∀ n : ℝ, 0 < n → StrictMonoOn (V n) (Ici 0) := by
  intro h
  have hq := qStar_pos (n := 1) zero_le_one
  have a := h 1 one_pos (mem_Ici.2 le_rfl) (mem_Ici.2 hq.le) hq
  have b := V_qStar_lt_one (n := 1) one_pos
  rw [V_zero] at a
  linarith

/-- NC-C13. The ν-rule with threshold 1. At `ν = 1, q = 3/2`: `∂𝒱/∂ν < 0`. -/
theorem ncC13_nu_threshold_one : ¬ ∀ n x : ℝ, 0 < n → 0 ≤ x → (0 < dVdnu n x ↔ 1 < x) := by
  intro h
  have := (h 1 (3 / 2) one_pos (by norm_num)).2 (by norm_num)
  norm_num [dVdnu] at this

/-! ### Removed or weakened assumptions -/

/-- NC-C14. `q ≥ 0` removed: `q⋆` the only zero of `∂𝒱/∂q`. At `ν = 3, q = −2` (`νq + 2 = −4`). -/
theorem ncC14_unique_root_without_sign :
    ¬ ∀ n x : ℝ, 0 < n → n * x + 2 ≠ 0 → (dVdq n x = 0 ↔ x = qStar n) := by
  intro h
  have := (h 3 (-2) (by norm_num) (by norm_num)).1 (by norm_num [dVdq])
  rw [qStar_three] at this
  norm_num at this

/-- NC-C15. `q ≥ 0` removed: `q⋆` minimises `𝒱`. At `ν = 1, q = −4`: `𝒱 = −5`. -/
theorem ncC15_minimum_without_sign :
    ¬ ∀ n x : ℝ, 0 < n → n * x + 2 ≠ 0 → V n (qStar n) ≤ V n x := by
  intro h
  have a := h 1 (-4) one_pos (by norm_num)
  have b := qStar_pos (n := 1) zero_le_one
  rw [V_qStar zero_le_one] at a
  norm_num [V] at a
  linarith

/-- NC-C16. `ν > 0` weakened to `ν ≥ 0`: unique stationary point. At `ν = 0`, `∂𝒱/∂q = 0` at `q = 5`. -/
theorem ncC16_nu_zero : ¬ ∀ n x : ℝ, 0 ≤ n → 0 ≤ x → (dVdq n x = 0 ↔ x = qStar n) := by
  intro h
  have := (h 0 5 le_rfl (by norm_num)).1 (by simp [dVdq])
  rw [qStar_zero] at this
  norm_num at this

/-- NC-C17 (depends on `a / 0 = 0`). Envelope identity at `ν = −1`: `𝒱(−1, 2) = 0/0`. -/
theorem ncC17_nu_minus_one : ¬ ∀ n : ℝ, -1 ≤ n → V n (qStar n) = qStar n := by
  intro h
  have := h (-1) le_rfl
  have hq : qStar (-1) = 2 := by norm_num [qStar]
  rw [hq] at this
  norm_num [V] at this

/-- NC-C18 (depends on `a / 0 = 0`). `Σ = 0` in `q(G⋆) = q⋆(ν)`. At `λ = Π = 1`: `0` against `1`. -/
theorem ncC18_sigma_zero :
    ¬ ∀ lam Sig Pi : ℝ, 0 < lam → 0 ≤ Sig → 0 < Pi →
      q lam Sig Pi (gStar lam Sig Pi) = qStar (nu lam Sig Pi) := by
  intro h
  have := h 1 0 1 one_pos le_rfl one_pos
  norm_num [q, gStar, nu, floorVar, qStar] at this

/-- NC-C19. `λ < 0` in `q(G⋆) = q⋆(ν)`. At `λ = −1, Σ = 4, Π = 1`: `−1` against `1/2`. -/
theorem ncC19_lambda_negative :
    ¬ ∀ lam Sig Pi : ℝ, lam ≠ 0 → 0 < Sig → 0 < Pi →
      q lam Sig Pi (gStar lam Sig Pi) = qStar (nu lam Sig Pi) := by
  intro h
  have := h (-1) 4 1 (by norm_num) (by norm_num) one_pos
  unfold q gStar nu floorVar qStar at this
  rw [sqrt_of_eq_sq (b := 3) (by norm_num) (by norm_num),
    sqrt_of_eq_sq (a := 1 + 2 * (4 / -1) * 1 / -1) (b := 3) (by norm_num) (by norm_num)] at this
  norm_num at this

/-- NC-C20. Riccati root with `√(λ² + ΣΠ)`. At `λ = 1, Σ = 24, Π = 1`: residual `−32`. -/
theorem ncC20_riccati_wrong_root :
    ¬ ∀ lam Sig Pi : ℝ, 0 < lam → 0 < Sig → 0 < Pi →
      2 * Sig - 2 * lam * (2 * Sig / (lam + Real.sqrt (lam ^ 2 + Sig * Pi)))
        - Pi * (2 * Sig / (lam + Real.sqrt (lam ^ 2 + Sig * Pi))) ^ 2 = 0 := by
  intro h
  have := h 1 24 1 one_pos (by norm_num) one_pos
  rw [sqrt_of_eq_sq (b := 5) (by norm_num) (by norm_num)] at this
  norm_num at this

/-! ### Boundary cases -/

/-- NC-C21. `q = 0` a stationary point. `∂𝒱/∂q(1, 0) = −1/2`. -/
theorem ncC21_zero_stationary : ¬ ∀ n : ℝ, 0 < n → dVdq n 0 = 0 := by
  intro h
  have := h 1 one_pos
  norm_num [dVdq] at this

/-- NC-C22. Strict minimality at every gain. False at `G = G⋆`. -/
theorem ncC22_strict_everywhere :
    ¬ ∀ lam Sig Pi G : ℝ, 0 < lam → 0 < Sig → 0 < Pi → 0 ≤ G →
      sigStar lam Sig Pi < variance lam Sig Pi G := by
  intro h
  have := h 1 1 1 (gStar 1 1 1) one_pos one_pos one_pos (gStar_pos one_pos one_pos one_pos).le
  rw [variance_gStar one_pos one_pos one_pos] at this
  exact lt_irrefl _ this

end RLT.KF001C.Controls
