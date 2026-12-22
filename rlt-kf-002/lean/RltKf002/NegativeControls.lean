/-
RLT-KF-002 negative controls (REGISTRATION.md section 5): altered statements, each refuted at an explicit point.
A control marked † depends on Lean's convention a/0 = 0. Reference point: λ = Σ = v = 1, τ = 4, where A = 9/4,
B = 8, C = 4, P = 4/9 and the other root of the quadratic is −4.
-/
import RltKf002.MatchedVariance

namespace RLT.KF002.Controls
open Set Filter Topology

theorem coefs_ref : coefA 1 4 = 9 / 4 ∧ coefB 1 1 1 = 8 ∧ coefC 1 1 = 4 := by
  unfold coefA coefB coefC; norm_num

theorem errP_ref : errP 1 1 1 4 = 4 / 9 := by
  refine ((errP_iff one_pos one_pos one_pos (by norm_num) (by norm_num)).1 ?_).symm
  rw [coefs_ref.1, coefs_ref.2.1, coefs_ref.2.2]; norm_num

theorem coefA_ref_one : coefA 1 1 = 0 := by unfold coefA; norm_num

/-! ## Altered coefficients -/

/-- NC-T01. B = 2(Σ + λv). -/
theorem ncT01_coefB : ¬ ∀ lam Sig v tau : ℝ, 0 < lam → 0 < Sig → 0 < v → 0 < tau →
    coefA lam tau * rootP (coefA lam tau) (2 * (Sig + lam * v)) (coefC Sig v) ^ 2
      + coefB lam Sig v * rootP (coefA lam tau) (2 * (Sig + lam * v)) (coefC Sig v) - coefC Sig v = 0 := fun h => by
  have := h 1 1 1 1 one_pos one_pos one_pos one_pos
  rw [coefA_ref_one, rootP_zero (by norm_num), coefs_ref.2.1, coefs_ref.2.2] at this
  norm_num at this

/-- NC-T02. C = 2Σv. -/
theorem ncT02_coefC : ¬ ∀ lam Sig v tau : ℝ, 0 < lam → 0 < Sig → 0 < v → 0 < tau →
    coefA lam tau * rootP (coefA lam tau) (coefB lam Sig v) (2 * Sig * v) ^ 2
      + coefB lam Sig v * rootP (coefA lam tau) (coefB lam Sig v) (2 * Sig * v) - coefC Sig v = 0 := fun h => by
  have := h 1 1 1 1 one_pos one_pos one_pos one_pos
  rw [coefA_ref_one, coefs_ref.2.1, rootP_zero (by norm_num), coefs_ref.2.2] at this
  norm_num at this

/-- NC-T03. Discriminant B² + AC. -/
theorem ncT03_discriminant : ¬ ∀ A B C : ℝ, 0 ≤ A → 0 < B → 0 < C →
    A * (2 * C / (B + Real.sqrt (B ^ 2 + A * C))) ^ 2 + B * (2 * C / (B + Real.sqrt (B ^ 2 + A * C))) - C = 0 :=
  fun h => by
  have h1 := h (9 / 4) 8 4 (by norm_num) (by norm_num) (by norm_num)
  have hr : (4 / 9 : ℝ) = rootP (9 / 4) 8 4 :=
    (posRoot_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 (by norm_num)
  rw [posRoot_iff (by norm_num) (by norm_num) (by norm_num) (by positivity), ← hr] at h1
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 8 ^ 2 + 9 / 4 * 4 by norm_num)
  rw [div_eq_div_iff (by positivity) (by norm_num)] at h1
  nlinarith

/-- NC-T11. A = (1 − λτ)/τ loses the reciprocal symmetry. -/
theorem ncT11_coefA_without_square : ¬ ∀ lam tau : ℝ, 0 < lam → 0 < tau →
    (1 - lam * (1 / (lam ^ 2 * tau))) / (1 / (lam ^ 2 * tau)) = (1 - lam * tau) / tau := fun h => by
  have := h 1 4 one_pos (by norm_num); norm_num at this

/-- NC-T12. A = (1 − λτ)² loses the reciprocal symmetry. -/
theorem ncT12_coefA_without_tau : ¬ ∀ lam tau : ℝ, 0 < lam → 0 < tau →
    (1 - lam * (1 / (lam ^ 2 * tau))) ^ 2 = (1 - lam * tau) ^ 2 := fun h => by
  have := h 1 4 one_pos (by norm_num); norm_num at this

/-! ## Root selection -/

/-- NC-T04. The conjugate form 2C/(B − √(B² + 4AC)) solves the equation at the reference point and is −4 there. -/
theorem ncT04_conjugate_root :
    (2 * 4 / (8 - Real.sqrt (8 ^ 2 + 4 * (9 / 4) * 4)) = (-4 : ℝ) ∧ (9 / 4 : ℝ) * (-4) ^ 2 + 8 * (-4) - 4 = 0) ∧
    ¬ ∀ A B C : ℝ, 0 ≤ A → 0 < B → 0 < C → 0 < 2 * C / (B - Real.sqrt (B ^ 2 + 4 * A * C)) := by
  have hs : Real.sqrt (8 ^ 2 + 4 * (9 / 4) * 4) = 10 := by
    rw [show (8 ^ 2 + 4 * (9 / 4) * 4 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨⟨by rw [hs]; norm_num, by norm_num⟩, fun h => ?_⟩
  have := h (9 / 4) 8 4 (by norm_num) (by norm_num) (by norm_num)
  rw [hs] at this; norm_num at this

/-- NC-T05 †. The textbook form fails in the degenerate case A = 0. -/
theorem ncT05_textbook_degenerate : ¬ ∀ A B C : ℝ, 0 ≤ A → 0 < B → 0 < C →
    A * ((-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)) ^ 2
      + B * ((-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)) - C = 0 := fun h => by
  have := h 0 1 1 le_rfl one_pos one_pos; norm_num at this

/-- NC-T06. Uniqueness without positivity. -/
theorem ncT06_unique_without_sign : ¬ ∀ lam Sig v tau p : ℝ, 0 < lam → 0 < Sig → 0 < v → 0 < tau →
    coefA lam tau * p ^ 2 + coefB lam Sig v * p - coefC Sig v = 0 → p = errP lam Sig v tau := fun h => by
  have := h 1 1 1 4 (-4) one_pos one_pos one_pos (by norm_num)
    (by rw [coefs_ref.1, coefs_ref.2.1, coefs_ref.2.2]; norm_num)
  rw [errP_ref] at this; norm_num at this

/-! ## Altered hypotheses -/

/-- NC-T07. A ≥ 0 dropped: two positive roots. -/
theorem ncT07_A_negative : ¬ ∀ A B C : ℝ, 0 < B → 0 < C → ∃! p : ℝ, 0 < p ∧ A * p ^ 2 + B * p - C = 0 := fun h => by
  have := (h (-1) 3 2 (by norm_num) (by norm_num)).unique (y₁ := 1) (y₂ := 2) (by norm_num) (by norm_num)
  norm_num at this

/-- NC-T08. C = 0 (v = 0 or Σ = 0): no positive root. -/
theorem ncT08_C_zero : ¬ ∀ A B C : ℝ, 0 ≤ A → 0 < B → 0 ≤ C → ∃ p : ℝ, 0 < p ∧ A * p ^ 2 + B * p - C = 0 := fun h => by
  obtain ⟨p, hp, h1⟩ := h 0 1 0 le_rfl one_pos le_rfl
  linarith

/-- NC-T09. λ > 0 dropped (Σ + λv > 0 kept): the printed maximum is not attained. -/
theorem ncT09_lambda_negative : ¬ ∀ lam Sig v : ℝ, 0 < Sig → 0 < v → 0 < Sig + lam * v →
    ∃ tau : ℝ, 0 < tau ∧ errP lam Sig v tau = peakP lam Sig v := fun h => by
  obtain ⟨tau, ht, h1⟩ := h (-1) 2 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := rootP_quadratic (coefA_nonneg (lam := -1) ht) (show 0 < coefB (-1) 2 1 by unfold coefB; norm_num)
    (show 0 < coefC 2 1 by unfold coefC; norm_num)
  change coefA (-1) tau * errP (-1) 2 1 tau ^ 2 + _ * errP (-1) 2 1 tau - _ = 0 at h2
  rw [h1] at h2
  have h3 : 0 < coefA (-1) tau := by unfold coefA; exact div_pos (by nlinarith) ht
  unfold peakP coefB coefC at h2
  norm_num at h2
  linarith

/-- NC-T10 †. τ = 0 admitted: A(0) reads as 1/0 = 0, which puts P(0) at the maximum. -/
theorem ncT10_tau_zero : ¬ ∀ lam Sig v : ℝ, 0 < lam → 0 < Sig → 0 < v →
    StrictMonoOn (errP lam Sig v) (Icc 0 (1 / lam)) := fun h => by
  have h1 := h 1 1 1 one_pos one_pos one_pos (a := 0) (b := 1) (by norm_num) (by norm_num) one_pos
  unfold errP at h1
  rw [coefA_ref_one, show coefA 1 0 = 0 by unfold coefA; norm_num] at h1
  exact lt_irrefl _ h1

/-- NC-T27. R² = 0 admitted: the failure set is all of (0, ∞), not a window. -/
theorem ncT27_tolerance_zero : ¬ ∀ lam Sig v r : ℝ, 0 < lam → 0 < Sig → 0 < v → 0 ≤ r → r < peakP lam Sig v →
    IsWindow (failureSet lam Sig v r) := fun h => by
  obtain ⟨a, b, ha, -, h1⟩ := h 1 1 1 0 one_pos one_pos one_pos le_rfl (peakP_pos one_pos one_pos one_pos)
  have h2 : a / 2 ∈ failureSet 1 1 1 0 := ⟨by positivity, errP_pos one_pos one_pos one_pos _⟩
  rw [h1] at h2
  linarith [h2.1]

/-! ## Symmetry and direction -/

/-- NC-T13. Partner 1/(λτ). -/
theorem ncT13_wrong_partner : ¬ ∀ lam Sig v tau : ℝ, 0 < lam → 0 < Sig → 0 < v → 0 < tau →
    errP lam Sig v (1 / (lam * tau)) = errP lam Sig v tau := fun h => by
  have := h 2 1 1 1 two_pos one_pos one_pos one_pos
  rw [errP_eq_errP_iff two_pos one_pos one_pos (by norm_num) one_pos] at this
  norm_num at this

/-- NC-T14. Linear symmetry about 1/λ. -/
theorem ncT14_linear_symmetry : ¬ ∀ lam Sig v d : ℝ, 0 < lam → 0 < Sig → 0 < v → 0 < d → d < 1 / lam →
    errP lam Sig v (1 / lam + d) = errP lam Sig v (1 / lam - d) := fun h => by
  have := h 1 1 1 (1 / 2) one_pos one_pos one_pos (by norm_num) (by norm_num)
  rw [errP_eq_errP_iff one_pos one_pos one_pos (by norm_num) (by norm_num)] at this
  norm_num at this

/-- NC-T15. P increasing in A. -/
theorem ncT15_direction : ¬ ∀ B C : ℝ, 0 < B → 0 < C → StrictMonoOn (fun A => rootP A B C) (Ici 0) := fun h => by
  have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.2 le_rfl
  have h1 : (1 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.2 zero_le_one
  exact lt_asymm (h 1 1 one_pos one_pos h0 h1 one_pos) (rootP_strictAntiOn one_pos one_pos h0 h1 one_pos)

/-! ## The maximum -/

/-- NC-T16. Maximum at 1/λ². -/
theorem ncT16_position : ¬ ∀ lam Sig v tau : ℝ, 0 < lam → 0 < Sig → 0 < v → 0 < tau →
    errP lam Sig v tau ≤ errP lam Sig v (1 / lam ^ 2) := fun h => by
  have h1 := h 2 1 1 (1 / 2) two_pos one_pos one_pos (by norm_num)
  rw [errP_inv two_pos one_pos one_pos] at h1
  have h2 := (errP_eq_peakP_iff two_pos one_pos one_pos (by norm_num)).1
    (le_antisymm (errP_le_peakP two_pos one_pos one_pos (tau := 1 / 2 ^ 2) (by norm_num)) h1)
  norm_num at h2

/-- NC-T17. P_max = Σv/(Σ + v). -/
theorem ncT17_value : ¬ ∀ lam Sig v : ℝ, 0 < lam → 0 < Sig → 0 < v →
    errP lam Sig v (1 / lam) = Sig * v / (Sig + v) := fun h => by
  have := h 2 1 1 two_pos one_pos one_pos
  rw [errP_inv two_pos one_pos one_pos] at this
  unfold peakP at this; norm_num at this

/-! ## Asymptotics -/

/-- NC-T18. P ~ √(Σvτ) at 0⁺: the ratio tends to 2. -/
theorem ncT18_constant_zero : ¬ ∀ lam Sig v : ℝ, 0 < lam → 0 < Sig → 0 < v →
    Tendsto (fun tau => errP lam Sig v tau / Real.sqrt (Sig * v * tau)) (𝓝[>] 0) (𝓝 1) := fun h => by
  have h1 := h 1 1 1 one_pos one_pos one_pos
  have h2 := (tendsto_ratio_zero (one_pos : (0 : ℝ) < 1) (one_pos : (0 : ℝ) < 1) (one_pos : (0 : ℝ) < 1)).const_mul 2
  have h3 : (fun tau : ℝ => 2 * (errP 1 1 1 tau / (2 * Real.sqrt (1 * 1 * tau)))) =
      fun tau => errP 1 1 1 tau / Real.sqrt (1 * 1 * tau) := by
    funext tau; rw [← mul_div_assoc, mul_div_mul_left _ _ (two_ne_zero)]
  rw [h3] at h2
  have := tendsto_nhds_unique h1 h2
  norm_num at this

/-- NC-T19. The ordinary limit 0 does not give the ratio limit 1. -/
theorem ncT19_limit_is_not_ratio : ¬ ∀ f : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝 0) →
    Tendsto (fun tau => f tau / (2 * Real.sqrt (1 * 1 * tau))) (𝓝[>] 0) (𝓝 1) := fun h => by
  have h1 := h (fun _ => 0) tendsto_const_nhds
  simp only [zero_div] at h1
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h1)

/-- NC-T20. P ~ 2√(Σv/τ) at ∞, the factor 1/λ dropped: the ratio tends to 1/λ. -/
theorem ncT20_constant_infinity : ¬ ∀ lam Sig v : ℝ, 0 < lam → 0 < Sig → 0 < v →
    Tendsto (fun tau => errP lam Sig v tau / (2 * Real.sqrt (Sig * v / tau))) atTop (𝓝 1) := fun h => by
  have h1 := h 2 1 1 two_pos one_pos one_pos
  have h2 := (tendsto_ratio_atTop (two_pos : (0 : ℝ) < 2) (one_pos : (0 : ℝ) < 1) (one_pos : (0 : ℝ) < 1)).const_mul (1 / 2)
  have h3 : (fun tau : ℝ => 1 / 2 * (errP 2 1 1 tau / (2 / 2 * Real.sqrt (1 * 1 / tau)))) =
      fun tau => errP 2 1 1 tau / (2 * Real.sqrt (1 * 1 / tau)) := by
    funext tau; rw [div_self two_ne_zero, one_mul, div_mul_div_comm, one_mul]
  rw [h3] at h2
  have := tendsto_nhds_unique h1 h2
  norm_num at this

/-! ## Window boundaries and thresholds -/

/-- A point with P = 4/9 at λ = Σ = v = 1 is 4 or 1/4. -/
theorem boundary_ref {t : ℝ} (ht : 0 < t) (h : errP 1 1 1 t = 4 / 9) : t = 4 ∨ t * 4 = 1 := by
  rw [← errP_ref, errP_eq_errP_iff one_pos one_pos one_pos ht (by norm_num)] at h
  simpa using h

/-- NC-T21. A_R = (C − BR²)/R². -/
theorem ncT21_threshold_power : ¬ ∀ lam Sig v r : ℝ, 0 < lam → 0 < Sig → 0 < v → 0 < r → r < peakP lam Sig v →
    errP lam Sig v (((2 * lam + (coefC Sig v - coefB lam Sig v * r) / r) +
      Real.sqrt ((coefC Sig v - coefB lam Sig v * r) / r * (4 * lam + (coefC Sig v - coefB lam Sig v * r) / r)))
        / (2 * lam ^ 2)) = r := fun h => by
  have h1 := h 1 1 1 (4 / 9) one_pos one_pos one_pos (by norm_num) (by unfold peakP; norm_num)
  rw [coefs_ref.2.1, coefs_ref.2.2, show ((4 - 8 * (4 / 9)) / (4 / 9) : ℝ) = 1 by norm_num] at h1
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 * (4 * 1 + 1) by norm_num)
  have h0 := Real.sqrt_nonneg (1 * (4 * 1 + 1))
  have h2 := boundary_ref (by positivity) h1
  generalize Real.sqrt (1 * (4 * 1 + 1)) = s at hs h0 h2
  rcases h2 with h2 | h2
  · have h3 : s = 5 := by linarith
    rw [h3] at hs; norm_num at hs
  · linarith

/-- NC-T22. Radicand A_R(2λ + A_R). -/
theorem ncT22_radicand : ¬ ∀ lam Sig v r : ℝ, 0 < lam → 0 < Sig → 0 < v → 0 < r → r < peakP lam Sig v →
    errP lam Sig v (((2 * lam + thrA lam Sig v r) + Real.sqrt (thrA lam Sig v r * (2 * lam + thrA lam Sig v r)))
      / (2 * lam ^ 2)) = r := fun h => by
  have h1 := h 1 1 1 (4 / 9) one_pos one_pos one_pos (by norm_num) (by unfold peakP; norm_num)
  rw [show thrA 1 1 1 (4 / 9) = 9 / 4 by unfold thrA coefB coefC; norm_num] at h1
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 9 / 4 * (2 * 1 + 9 / 4) by norm_num)
  have h0 := Real.sqrt_nonneg (9 / 4 * (2 * 1 + 9 / 4))
  rcases boundary_ref (by positivity) h1 with h2 | h2 <;> nlinarith

/-- NC-T23. τ₋τ₊ = 1/λ. -/
theorem ncT23_product : ¬ ∀ lam Sig v r : ℝ, 0 < lam → 0 < Sig → 0 < v → 0 < r → r < peakP lam Sig v →
    tauMinus lam Sig v r * tauPlus lam Sig v r = 1 / lam := fun h => by
  have hP : (1 / 4 : ℝ) < peakP 2 1 1 := by unfold peakP; norm_num
  have h1 := h 2 1 1 (1 / 4) two_pos one_pos one_pos (by norm_num) hP
  rw [tau_mul two_pos one_pos one_pos (by norm_num) hP] at h1
  norm_num at h1

/-- NC-T24. Closed window. -/
theorem ncT24_closed_window : ¬ ∀ lam Sig v r : ℝ, 0 < lam → 0 < Sig → 0 < v → 0 < r → r < peakP lam Sig v →
    failureSet lam Sig v r = Icc (tauMinus lam Sig v r) (tauPlus lam Sig v r) := fun h => by
  have hP : (4 / 9 : ℝ) < peakP 1 1 1 := by unfold peakP; norm_num
  have h1 := h 1 1 1 (4 / 9) one_pos one_pos one_pos (by norm_num) hP
  have ho := tau_order one_pos one_pos one_pos (by norm_num) hP
  have h2 : tauPlus 1 1 1 (4 / 9) ∈ failureSet 1 1 1 (4 / 9) := by
    rw [h1]; exact ⟨(ho.2.1.trans ho.2.2).le, le_rfl⟩
  exact absurd (errP_boundary one_pos one_pos one_pos (by norm_num) hP).2 h2.2.ne'

/-- NC-T25. Weak failure convention P ≥ R²: at R² = P_max the point 1/λ remains. -/
theorem ncT25_weak_convention : ¬ ∀ lam Sig v r : ℝ, 0 < lam → 0 < Sig → 0 < v → peakP lam Sig v ≤ r →
    {tau | 0 < tau ∧ r ≤ errP lam Sig v tau} = ∅ := fun h => by
  have h1 := h 1 1 1 _ one_pos one_pos one_pos le_rfl
  have h2 : (1 / 1 : ℝ) ∈ {tau | 0 < tau ∧ peakP 1 1 1 ≤ errP 1 1 1 tau} :=
    ⟨by norm_num, (errP_inv one_pos one_pos one_pos).ge⟩
  rw [h1] at h2
  exact h2

/-- NC-T26. A window for every tolerance below the floor F = Σ/λ. -/
theorem ncT26_window_below_floor : ¬ ∀ lam Sig v r : ℝ, 0 < lam → 0 < Sig → 0 < v → 0 < r → r < Sig / lam →
    IsWindow (failureSet lam Sig v r) := fun h => by
  have h1 := h 1 1 1 (3 / 4) one_pos one_pos one_pos (by norm_num) (by norm_num)
  rw [failureSet_isWindow_iff one_pos one_pos one_pos (by norm_num)] at h1
  unfold peakP at h1; norm_num at h1

end RLT.KF002.Controls
