/-
RLT-KF-004, part 6: the stationary Ornstein-Uhlenbeck signal on the whole line and its density (KE-X1, KE-X2, KE-X3).
-/
import RltKf004.Existence

namespace RLT.KF004

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal FourierTransform

theorem ouDens_signal {lam Sig : ℝ} (hl : 0 < lam) (hS : 0 ≤ Sig) : SignalDensity (ouDens lam Sig) where
  meas := by unfold ouDens; fun_prop
  nonneg ω := by unfold ouDens; positivity
  even ω := by simp [ouDens]
  integrable := by
    have hm : 0 < min (lam ^ 2) 1 := lt_min (by positivity) one_pos
    have hme : Measurable (ouDens lam Sig) := by unfold ouDens; fun_prop
    refine (integrable_inv_one_add_sq.const_mul (2 * Sig / min (lam ^ 2) 1)).mono' hme.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (by unfold ouDens; positivity), ouDens, div_mul_eq_mul_div, ← div_eq_mul_inv, div_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith [min_le_left (lam ^ 2) 1, min_le_right (lam ^ 2) 1, sq_nonneg ω]

theorem ouDens_pos {lam Sig : ℝ} (hl : 0 < lam) (hS : 0 < Sig) (ω : ℝ) : 0 < ouDens lam Sig ω := by
  unfold ouDens; positivity

section Transform

theorem integrable_exp_abs {lam : ℝ} (hl : 0 < lam) : Integrable fun t : ℝ => Real.exp (-lam * |t|) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Iic hl 0).congr_fun (fun t ht => ?_) measurableSet_Iic
    simp only [abs_of_nonpos (show t ≤ 0 from ht)]
    ring_nf
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hl) 0).congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [abs_of_pos (show 0 < t from ht)]

/-- The transform of `e^{-λ|t|}`. -/
theorem integral_exp_abs {lam : ℝ} (hl : 0 < lam) (ω : ℝ) :
    ∫ t : ℝ, ((Real.exp (-lam * |t|) : ℝ) : ℂ) * Complex.exp (ω * t * Complex.I) = ((2 * lam / (lam ^ 2 + ω ^ 2) : ℝ) : ℂ) := by
  have hi : Integrable fun t : ℝ => ((Real.exp (-lam * |t|) : ℝ) : ℂ) * Complex.exp (ω * t * Complex.I) :=
    ((integrable_exp_abs hl).ofReal (𝕜 := ℂ)).mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun t => by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hi.integrableOn hi.integrableOn]
  have e1 : ∫ t in Iic (0 : ℝ), ((Real.exp (-lam * |t|) : ℝ) : ℂ) * Complex.exp (ω * t * Complex.I)
      = ∫ t : ℝ in Iic (0 : ℝ), Complex.exp ((lam + ω * Complex.I) * t) := by
    refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
    simp only [abs_of_nonpos (show t ≤ 0 from ht)]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e2 : ∫ t in Ioi (0 : ℝ), ((Real.exp (-lam * |t|) : ℝ) : ℂ) * Complex.exp (ω * t * Complex.I)
      = ∫ t : ℝ in Ioi (0 : ℝ), Complex.exp ((-lam + ω * Complex.I) * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [abs_of_pos (show 0 < t from ht)]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e1, e2, integral_exp_mul_complex_Iic (by simpa using hl), integral_exp_mul_complex_Ioi (by simpa using hl)]
  have h1 : (lam + ω * Complex.I : ℂ) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; exact hl.ne' this
  have h2 : (-lam + ω * Complex.I : ℂ) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; exact hl.ne' this
  have h3 : ((lam : ℂ) ^ 2 + ω ^ 2) ≠ 0 := by exact_mod_cast (by positivity : lam ^ 2 + ω ^ 2 ≠ 0)
  push_cast
  simp only [mul_zero, Complex.exp_zero]
  rw [div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
  linear_combination (-(2 * lam * (ω : ℂ) ^ 2)) * Complex.I_sq

/-- KE-X2. The covariance `(Σ/λ) e^{-λ|t|}` has the density `2Σ/(λ² + ω²)`. -/
theorem ou_transform {lam Sig : ℝ} (hl : 0 < lam) (hS : 0 ≤ Sig) (t : ℝ) :
    ∫ ω, Real.cos (t * ω) ∂spec (ouDens lam Sig) = Sig / lam * Real.exp (-lam * |t|) := by
  have hd := ouDens_signal hl hS
  have hd1 := ouDens_signal hl one_pos.le
  set f : ℝ → ℂ := fun t => ((Real.exp (-lam * |t|) : ℝ) : ℂ)
  have hfc : Continuous f := by fun_prop
  have hfi : Integrable f := (integrable_exp_abs hl).ofReal
  have hF : ∀ ξ : ℝ, 𝓕 f ξ = ((lam * ouDens lam 1 (2 * Real.pi * ξ) : ℝ) : ℂ) := fun ξ => by
    rw [Real.fourier_eq']
    have := integral_exp_abs hl (-(2 * Real.pi * ξ))
    rw [show lam * ouDens lam 1 (2 * Real.pi * ξ) = 2 * lam / (lam ^ 2 + (-(2 * Real.pi * ξ)) ^ 2) by unfold ouDens; ring, ← this]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [smul_eq_mul, f]
    rw [mul_comm]
    congr 2
    simp
    ring
  have hFi : Integrable (𝓕 f) := by
    rw [show 𝓕 f = fun ξ => ((lam * ouDens lam 1 (2 * Real.pi * ξ) : ℝ) : ℂ) from funext hF]
    exact ((hd1.integrable.comp_mul_left' (by positivity : (2 * Real.pi : ℝ) ≠ 0)).const_mul lam).ofReal
  have hinv := hfi.fourierInv_fourier_eq hFi (v := t) hfc.continuousAt
  rw [Real.fourierInv_eq'] at hinv
  have hre := congrArg Complex.re hinv
  have hcs : ∀ ξ : ℝ, Complex.exp (((2 * Real.pi * inner ℝ ξ t : ℝ) : ℂ) * Complex.I) • 𝓕 f ξ
      = ((lam * ouDens lam 1 (2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I) := fun ξ => by
    rw [hF, smul_eq_mul, mul_comm]
    congr 3
    simp
    ring
  have hi : Integrable fun ξ : ℝ => Complex.exp (((2 * Real.pi * inner ℝ ξ t : ℝ) : ℂ) * Complex.I) • 𝓕 f ξ := by
    simp only [smul_eq_mul]
    exact hFi.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun ξ => by rw [Complex.norm_exp_ofReal_mul_I])
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi] at hre
  simp only [Complex.reCLM_apply, hcs, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, f, Complex.ofReal_re] at hre
  have hsub := Measure.integral_comp_mul_left (fun ω : ℝ => lam * ouDens lam 1 ω * Real.cos (ω * t)) (2 * Real.pi)
  have hπ : 0 < (2 * Real.pi)⁻¹ := by positivity
  rw [hre, abs_of_pos hπ, smul_eq_mul] at hsub
  rw [integral_spec hd.meas hd.nonneg, hsub, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [ouDens]
  rw [mul_comm t ω]
  field_simp

end Transform

/-- KE-X1. A stationary Ornstein-Uhlenbeck signal on the whole line, with continuous paths. -/
theorem exists_ou {lam Sig : ℝ} (hl : 0 < lam) (hS : 0 ≤ Sig) :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (s : ℝ → Ω → ℝ), IsProbabilityMeasure P ∧ IsSignal P s (ouDens lam Sig) ∧
      ∀ t r, ∫ ω, s t ω * s r ω ∂P = Sig / lam * Real.exp (-lam * |t - r|) := by
  obtain ⟨P, B, hP, hB, hm, hc⟩ := KF001D.exists_brownian
  set τ : ℝ → ℝ≥0 := fun t => (Real.exp (2 * lam * t)).toNNReal
  have hτ : ∀ t, ((τ t : ℝ≥0) : ℝ) = Real.exp (2 * lam * t) := fun t => Real.coe_toNNReal _ (Real.exp_pos _).le
  have hτc : Continuous τ := by fun_prop
  set s : ℝ → (ℝ≥0 → ℝ) → ℝ := fun t ω => √(Sig / lam) * Real.exp (-lam * t) * B (τ t) ω
  have hcov : ∀ t r, ∫ ω, s t ω * s r ω ∂P = Sig / lam * Real.exp (-lam * |t - r|) := by
    intro t r
    have e : ∀ ω, s t ω * s r ω = (√(Sig / lam) * √(Sig / lam)) * (Real.exp (-lam * t) * Real.exp (-lam * r)) * (B (τ t) ω * B (τ r) ω) :=
      fun ω => by simp only [s]; ring
    simp only [e]
    rw [integral_const_mul, KF001D.brownian_cov hB.toIsPreBrownianReal, Real.mul_self_sqrt (by positivity), NNReal.coe_min, hτ, hτ, mul_assoc,
      ← Real.exp_add]
    congr 1
    rcases le_total t r with h | h
    · rw [min_eq_left (Real.exp_le_exp.2 (by nlinarith)), ← Real.exp_add, abs_of_nonpos (by linarith)]
      ring_nf
    · rw [min_eq_right (Real.exp_le_exp.2 (by nlinarith)), ← Real.exp_add, abs_of_nonneg (by linarith)]
      ring_nf
  refine ⟨ℝ≥0 → ℝ, inferInstance, P, s, hP, ⟨ouDens_signal hl hS, fun t => (hm _).const_mul _, fun ω => ?_, ?_, fun t => ?_, fun t r => ?_⟩, hcov⟩
  · exact (by fun_prop : Continuous fun t : ℝ => √(Sig / lam) * Real.exp (-lam * t)).mul ((hc ω).comp hτc)
  · exact (hB.toIsPreBrownianReal.isGaussianProcess.comp_right τ).smul fun t => √(Sig / lam) * Real.exp (-lam * t)
  · simp only [s]
    rw [integral_const_mul, hB.toIsPreBrownianReal.integral_eval, mul_zero]
  · rw [hcov, ou_transform hl hS]

/-- KE-X3. The model exists for every Ornstein-Uhlenbeck signal and every admissible noise density. -/
theorem exists_model {lam Sig : ℝ} (hl : 0 < lam) (hS : 0 ≤ Sig) {S : ℝ → ℝ} (h : Admissible S) :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (s : ℝ → Ω → ℝ) (N : Span → Ω → ℝ),
      IsProbabilityMeasure P ∧ Model P s N (ouDens lam Sig) S := by
  obtain ⟨Ω₁, m₁, P₁, s, hP₁, hs, -⟩ := exists_ou hl hS
  obtain ⟨Ω₂, m₂, P₂, N, hP₂, hN⟩ := exists_noise h
  refine ⟨Ω₁ × Ω₂, inferInstance, P₁.prod P₂, fun t z => s t z.1, fun I z => N I z.2, inferInstance, model_prod hs hN⟩

end RLT.KF004
