/-
RLT-KF-001D: the law of the solution, and the stationary law. The noise is a Gaussian process with covariance `D min(s, t)`;
its weighted time integral is a limit of finite linear combinations. Row identifiers: REGISTRATION.md.
-/
import RltKf001D.Moments

namespace RLT.KF001D

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal

/-! ### Finite linear combinations -/

/-- Auxiliary: rounding down to the grid of step `1/(n+1)`. -/
noncomputable def grid (n : ℕ) (u : ℝ≥0) : ℝ≥0 := (⌊(n + 1 : ℝ≥0) * u⌋₊ : ℝ≥0) / (n + 1)

theorem grid_le (n : ℕ) (u : ℝ≥0) : grid n u ≤ u := by
  have h : (0 : ℝ≥0) < n + 1 := by positivity
  rw [grid, div_le_iff₀ h, mul_comm u]
  exact Nat.floor_le zero_le

theorem le_grid (n : ℕ) (u : ℝ≥0) : (u : ℝ) - 1 / (n + 1) ≤ grid n u := by
  have h : (0 : ℝ) < n + 1 := by positivity
  have h2 : ((n + 1 : ℝ≥0) * u : ℝ) < ⌊(n + 1 : ℝ≥0) * u⌋₊ + 1 := by exact_mod_cast Nat.lt_floor_add_one ((n + 1 : ℝ≥0) * u)
  rw [grid]
  push_cast at h2 ⊢
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h]
  linarith

theorem tendsto_grid (u : ℝ≥0) : Tendsto (fun n => grid n u) atTop (𝓝 u) := by
  rw [← NNReal.tendsto_coe]
  have h1 : Tendsto (fun n : ℕ => (u : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (u - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (le_grid · u)
    fun n => by exact_mod_cast grid_le n u

theorem measurable_grid (n : ℕ) : Measurable (grid n) := by
  unfold grid
  fun_prop

/-- Auxiliary: the noise part is, for every continuous path, a limit of finite linear combinations with coefficients and times
that do not depend on the path. -/
theorem exists_approx (a : ℝ) (t : ℝ≥0) : ∃ (N : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (τ : ℕ → ℕ → ℝ≥0), ∀ m : ℝ≥0 → ℝ, Continuous m →
    Tendsto (fun n => ∑ i ∈ Finset.range (N n), c n i * m (τ n i)) atTop (𝓝 (noisePart a m t)) := by
  classical
  let K : ℕ → ℕ := fun n => ⌊(n + 1 : ℝ≥0) * t⌋₊ + 1
  let w : ℕ → ℕ → ℝ := fun n i =>
    ∫ u in Ioc (0 : ℝ) t, if ⌊(n + 1 : ℝ≥0) * u.toNNReal⌋₊ = i then Real.exp (-a * (t - u)) else 0
  refine ⟨fun n => K n + 1, fun n i => if i < K n then -a * w n i else 1,
    fun n i => if i < K n then (i : ℝ≥0) / (n + 1) else t, fun m hm => ?_⟩
  have hs : ∀ n, ∑ i ∈ Finset.range (K n), w n i * m ((i : ℝ≥0) / (n + 1))
      = ∫ u in Ioc (0 : ℝ) t, Real.exp (-a * (t - u)) * m (grid n u.toNNReal) := by
    intro n
    have hk : IntegrableOn (fun u : ℝ => Real.exp (-a * (t - u))) (Ioc 0 (t : ℝ)) :=
      ((by fun_prop : Continuous fun u : ℝ => Real.exp (-a * (t - u))).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hset : ∀ i, MeasurableSet {u : ℝ | ⌊(n + 1 : ℝ≥0) * u.toNNReal⌋₊ = i} := fun i =>
      (by fun_prop : Measurable fun u : ℝ => ⌊(n + 1 : ℝ≥0) * u.toNNReal⌋₊) (measurableSet_singleton i)
    have hi : ∀ i, IntegrableOn (fun u : ℝ => (if ⌊(n + 1 : ℝ≥0) * u.toNNReal⌋₊ = i then Real.exp (-a * (t - u)) else 0)
        * m ((i : ℝ≥0) / (n + 1))) (Ioc 0 (t : ℝ)) := fun i => by
      refine Integrable.mul_const ?_ _
      have := hk.indicator (hset i)
      refine this.congr (.of_forall fun u => ?_)
      simp [indicator]
    simp only [w, ← integral_mul_const]
    rw [← integral_finsetSum _ fun i _ => hi i]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    simp only [ite_mul, zero_mul, grid]
    rw [Finset.sum_ite_eq, if_pos]
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.floor_le_floor (mul_le_mul_right (Real.toNNReal_le_iff_le_coe.2 hu.2) _)
  have hlim : Tendsto (fun n => ∫ u in Ioc (0 : ℝ) t, Real.exp (-a * (t - u)) * m (grid n u.toNNReal)) atTop
      (𝓝 (wint a m t)) := by
    rw [wint_eq_setIntegral]
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn hm.continuousOn
    obtain ⟨C', hC'⟩ := bdd_kernel a t
    refine tendsto_integral_of_dominated_convergence (fun _ => C' * C) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
    · exact ((by fun_prop : Measurable fun u : ℝ => Real.exp (-a * (t - u))).mul
        (hm.measurable.comp ((measurable_grid n).comp measurable_real_toNNReal))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [norm_mul]
      exact mul_le_mul (hC' u hu) (hC _ ⟨zero_le, (grid_le n _).trans (Real.toNNReal_le_iff_le_coe.2 hu.2)⟩)
        (norm_nonneg _) ((norm_nonneg _).trans (hC' u hu))
    · exact .of_forall fun u => ((hm.tendsto _).comp (tendsto_grid u.toNNReal)).const_mul _
  have : Tendsto (fun n => m t - a * ∫ u in Ioc (0 : ℝ) t, Real.exp (-a * (t - u)) * m (grid n u.toNNReal)) atTop
      (𝓝 (noisePart a m t)) := tendsto_const_nhds.sub (hlim.const_mul a)
  refine this.congr fun n => ?_
  have e : ∀ i ∈ Finset.range (K n), (if i < K n then -a * w n i else 1) * m (if i < K n then (i : ℝ≥0) / (n + 1) else t)
      = -(a * (w n i * m ((i : ℝ≥0) / (n + 1)))) := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    simp only [hi', if_true]
    ring
  rw [Finset.sum_range_succ, Finset.sum_congr rfl e, Finset.sum_neg_distrib, ← Finset.mul_sum, hs n]
  simp
  ring

/-! ### Characteristic functions -/

section CharFun
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [hP : IsProbabilityMeasure P]

omit hP in
theorem charFun_map {X : Ω → ℝ} (hX : AEMeasurable X P) (ξ : ℝ) :
    charFun (P.map X) ξ = ∫ ω, cexp (ξ * X ω * I) ∂P := by
  rw [charFun_apply_real, integral_map hX (by fun_prop)]

omit hP in
theorem charFun_map_mul {X : Ω → ℝ} (hX : AEMeasurable X P) (c ξ : ℝ) :
    charFun (P.map fun ω => c * X ω) ξ = charFun (P.map X) (c * ξ) := by
  rw [charFun_map hX, charFun_map (hX.const_mul c)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only
  push_cast
  ring_nf

theorem tendsto_charFun_map {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) (ξ : ℝ) :
    Tendsto (fun n => charFun (P.map (X n)) ξ) atTop (𝓝 (charFun (P.map Y) ξ)) := by
  have hY : AEMeasurable Y P := aemeasurable_of_tendsto_metrizable_ae atTop hX h
  simp only [charFun_map (hX _), charFun_map hY]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
  · have := hX n
    exact (by fun_prop : AEMeasurable (fun ω => cexp (ξ * X n ω * I)) P).aestronglyMeasurable
  · refine .of_forall fun ω => ?_
    rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  · filter_upwards [h] with ω hω
    have hc : Continuous fun y : ℝ => cexp (ξ * y * I) := by fun_prop
    exact (hc.tendsto _).comp hω

theorem charFun_gaussian_centred (v : ℝ≥0) (ξ : ℝ) : charFun (gaussianReal 0 v) ξ = ((Real.exp (-(v * ξ ^ 2 / 2)) : ℝ) : ℂ) := by
  rw [charFun_gaussianReal]
  push_cast
  congr 1
  ring

/-- Auxiliary: an almost sure limit of centred Gaussian variables is a centred Gaussian variable. -/
theorem gaussian_of_tendsto {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {v : ℕ → ℝ≥0} (hX : ∀ n, HasLaw (X n) (gaussianReal 0 (v n)) P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) : ∃ w : ℝ≥0, P.map Y = gaussianReal 0 w := by
  have hm : ∀ n, AEMeasurable (X n) P := fun n => (hX n).aemeasurable
  have hY : AEMeasurable Y P := aemeasurable_of_tendsto_metrizable_ae atTop hm h
  have hl : ∀ ξ, Tendsto (fun n => ((Real.exp (-(v n * ξ ^ 2 / 2)) : ℝ) : ℂ)) atTop (𝓝 (charFun (P.map Y) ξ)) := fun ξ => by
    have := tendsto_charFun_map hm h ξ
    simpa only [(hX _).map_eq, charFun_gaussian_centred] using this
  have hre : ∀ ξ, Tendsto (fun n => Real.exp (-(v n * ξ ^ 2 / 2))) atTop (𝓝 (charFun (P.map Y) ξ).re) := fun ξ =>
    ((continuous_re.tendsto _).comp (hl ξ)).congr fun n => by simp only [Function.comp_apply, ofReal_re]
  -- a point where the limit is positive
  obtain ⟨ξ, hξ, hp⟩ : ∃ ξ : ℝ, 0 < ξ ∧ 0 < (charFun (P.map Y) ξ).re := by
    have hc : Tendsto (fun ξ => (charFun (P.map Y) ξ).re) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Continuous fun ξ => (charFun (P.map Y) ξ).re := continuous_re.comp continuous_charFun
      have := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have := (hc.eventually (lt_mem_nhds zero_lt_one)).and self_mem_nhdsWithin
    obtain ⟨ξ, h1, h2⟩ := this.exists
    exact ⟨ξ, h2, h1⟩
  have hv : Tendsto (fun n => (v n : ℝ)) atTop (𝓝 (-2 * Real.log (charFun (P.map Y) ξ).re / ξ ^ 2)) := by
    have := (((Real.continuousAt_log hp.ne').tendsto.comp (hre ξ)).const_mul (-2)).div_const (ξ ^ 2)
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, Real.log_exp]
    field_simp
  set w := -2 * Real.log (charFun (P.map Y) ξ).re / ξ ^ 2
  have hw : 0 ≤ w := ge_of_tendsto' hv fun n => (v n).coe_nonneg
  refine ⟨w.toNNReal, Measure.ext_of_charFun (funext fun η => ?_)⟩
  rw [charFun_gaussian_centred, Real.coe_toNNReal _ hw]
  refine tendsto_nhds_unique (hl η) ?_
  have hc : Continuous fun r : ℝ => ((Real.exp (-(r * η ^ 2 / 2)) : ℝ) : ℂ) := by fun_prop
  exact (hc.tendsto w).comp hv

/-- Auxiliary: for `X` independent of every `Yₙ`, the characteristic function of `X + lim Yₙ` factors. -/
theorem charFun_add_limit {X Y : Ω → ℝ} {Z : ℕ → Ω → ℝ} (hX : AEMeasurable X P) (hZ : ∀ n, AEMeasurable (Z n) P)
    (hi : ∀ n, IndepFun X (Z n) P) (h : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (Y ω))) (ξ : ℝ) :
    charFun (P.map fun ω => X ω + Y ω) ξ = charFun (P.map X) ξ * charFun (P.map Y) ξ := by
  have h1 := tendsto_charFun_map (X := fun n ω => X ω + Z n ω) (Y := fun ω => X ω + Y ω) (fun n => hX.add (hZ n))
    (h.mono fun ω hω => hω.const_add _) ξ
  have h2 := (tendsto_charFun_map hZ h ξ).const_mul (charFun (P.map X) ξ)
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  rw [(hi n).charFun_map_fun_add_eq_mul hX (hZ n)]
  rfl

end CharFun

/-! ### The law of the solution -/

section Law
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [hP : IsProbabilityMeasure P] {D a : ℝ} {M : ℝ≥0 → Ω → ℝ}
  {x₀ : Ω → ℝ} {x : ℝ≥0 → Ω → ℝ}

/-- The variance contributed by the noise, for every real `a`. -/
noncomputable def noiseVar (a D : ℝ) (t : ℝ≥0) : ℝ :=
  if a = 0 then D * t else ouVar a D t

theorem integral_noisePart_sq' (h : Driving D M P) (t : ℝ≥0) :
    ∫ ω, noisePart a (fun u => M u ω) t ^ 2 ∂P = noiseVar a D t := by
  by_cases ha : a = 0
  · rw [noiseVar, if_pos ha, ha, integral_noisePart_sq_zero h]
  · rw [noiseVar, if_neg ha, integral_noisePart_sq h ha]

theorem noiseVar_nonneg (h : Driving D M P) (t : ℝ≥0) : 0 ≤ noiseVar a D t := by
  rw [← integral_noisePart_sq' h]
  exact integral_nonneg fun ω => sq_nonneg _

theorem lincomb_gaussian (h : Driving D M P) (hG : IsGaussianProcess M P) (N : ℕ) (c : ℕ → ℝ) (τ : ℕ → ℝ≥0) :
    ∃ v : ℝ≥0, HasLaw (fun ω => ∑ i ∈ Finset.range N, c i * M (τ i) ω) (gaussianReal 0 v) P := by
  have h1 := ((hG.comp_right τ).smul c).hasGaussianLaw_sum (I := Finset.range N)
  have e : (∑ i ∈ Finset.range N, fun ω => c i • (M ∘ τ) i ω) = fun ω => ∑ i ∈ Finset.range N, c i * M (τ i) ω := by
    funext ω
    simp [Finset.sum_apply]
  rw [e] at h1
  have hm : ∫ ω, ∑ i ∈ Finset.range N, c i * M (τ i) ω ∂P = 0 := by
    rw [integral_finsetSum _ fun i _ => ((h.memLp (τ i)).integrable (by norm_num)).const_mul (c i)]
    simp [integral_const_mul, h.mean]
  refine ⟨Var[id; P.map fun ω => ∑ i ∈ Finset.range N, c i * M (τ i) ω].toNNReal, ⟨h1.aemeasurable, ?_⟩⟩
  have h2 := IsGaussian.eq_gaussianReal _ h1.isGaussian_map
  rw [integral_map h1.aemeasurable (by fun_prop)] at h2
  simp only [id, hm] at h2
  exact h2

/-- The noise part has a centred Gaussian law with the variance computed from the covariance. -/
theorem law_noisePart (h : Driving D M P) (hG : IsGaussianProcess M P) (t : ℝ≥0) :
    P.map (fun ω => noisePart a (fun u => M u ω) t) = gaussianReal 0 (noiseVar a D t).toNNReal := by
  obtain ⟨N, c, τ, hl⟩ := exists_approx a t
  choose v hv using fun n => lincomb_gaussian h hG (N n) (c n) (τ n)
  obtain ⟨w, hw⟩ := gaussian_of_tendsto hv (h.cont.mono fun ω hω => hl _ hω)
  have hm := (memLp_noisePart (a := a) h t).aestronglyMeasurable.aemeasurable
  have : (w : ℝ) = noiseVar a D t := by
    rw [← integral_noisePart_sq' h, ← variance_of_integral_eq_zero hm (integral_noisePart h t), ← variance_id_map hm, hw,
      variance_id_gaussianReal]
  rw [hw, ← this, Real.toNNReal_coe]

/-- The characteristic function of the solution, for an initial value independent of the noise. No moment is assumed. -/
theorem charFun_solution (h : Driving D M P) (hG : IsGaussianProcess M P) (h0 : AEMeasurable x₀ P)
    (hi : IndepFun x₀ (fun ω t => M t ω) P) (hx : ∀ᵐ ω ∂P, IsSol a (x₀ ω) (fun u => M u ω) (fun u => x u ω)) (t : ℝ≥0) (ξ : ℝ) :
    charFun (P.map (x t)) ξ
      = charFun (P.map x₀) (Real.exp (-a * t) * ξ) * ((Real.exp (-(noiseVar a D t * ξ ^ 2 / 2)) : ℝ) : ℂ) := by
  obtain ⟨N, c, τ, hl⟩ := exists_approx a t
  have hZ : ∀ n, AEMeasurable (fun ω => ∑ i ∈ Finset.range (N n), c n i * M (τ n i) ω) P := fun n =>
    Finset.aemeasurable_fun_sum _ fun i _ => ((h.memLp _).aestronglyMeasurable.aemeasurable).const_mul _
  have hind : ∀ n, IndepFun (fun ω => Real.exp (-a * t) * x₀ ω) (fun ω => ∑ i ∈ Finset.range (N n), c n i * M (τ n i) ω) P :=
    fun n => hi.comp (φ := fun y => Real.exp (-a * t) * y) (ψ := fun m : ℝ≥0 → ℝ => ∑ i ∈ Finset.range (N n), c n i * m (τ n i))
      (by fun_prop) (by fun_prop)
  rw [Measure.map_congr (ae_eq_mild h hx t), charFun_add_limit (h0.const_mul _) hZ hind (h.cont.mono fun ω hω => hl _ hω),
    law_noisePart h hG, charFun_gaussian_centred, Real.coe_toNNReal _ (noiseVar_nonneg h t), charFun_map_mul h0]

/-- KD-L1. The law of the solution at time `t`. -/
theorem law_solution (h : Driving D M P) (hG : IsGaussianProcess M P) (ha : a ≠ 0) (h0 : AEMeasurable x₀ P)
    (hi : IndepFun x₀ (fun ω t => M t ω) P) (hx : ∀ᵐ ω ∂P, IsSol a (x₀ ω) (fun u => M u ω) (fun u => x u ω)) (t : ℝ≥0) :
    P.map (x t) = (P.map fun ω => Real.exp (-a * t) * x₀ ω) ∗ gaussianReal 0 (ouVar a D t).toNNReal := by
  have hv : noiseVar a D t = ouVar a D t := if_neg ha
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  rw [charFun_conv, charFun_solution h hG h0 hi hx, charFun_gaussian_centred, ← hv, Real.coe_toNNReal _ (noiseVar_nonneg h t),
    charFun_map_mul h0]

/-- KD-S1. The law `N(0, D/(2a))` is kept by the dynamics. -/
theorem stationary_exists (h : Driving D M P) (hG : IsGaussianProcess M P) (ha : 0 < a) (hD : 0 ≤ D) (h0 : AEMeasurable x₀ P)
    (hi : IndepFun x₀ (fun ω t => M t ω) P) (hx : ∀ᵐ ω ∂P, IsSol a (x₀ ω) (fun u => M u ω) (fun u => x u ω))
    (hl : P.map x₀ = gaussianReal 0 (D / (2 * a)).toNNReal) (t : ℝ≥0) : P.map (x t) = P.map x₀ := by
  refine hl ▸ Measure.ext_of_charFun (funext fun ξ => ?_)
  rw [charFun_solution h hG h0 hi hx, hl, charFun_gaussian_centred, charFun_gaussian_centred, ← ofReal_mul, ← Real.exp_add,
    Real.coe_toNNReal _ (by positivity), noiseVar, if_neg ha.ne', ouVar]
  have hq : Real.exp (-2 * a * t) = Real.exp (-a * t) ^ 2 := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  rw [hq]
  congr 2
  field_simp
  ring

theorem tendsto_charFun_solution (h : Driving D M P) (hG : IsGaussianProcess M P) (ha : 0 < a) (hD : 0 ≤ D)
    (h0 : AEMeasurable x₀ P) (hi : IndepFun x₀ (fun ω t => M t ω) P)
    (hx : ∀ᵐ ω ∂P, IsSol a (x₀ ω) (fun u => M u ω) (fun u => x u ω)) (ξ : ℝ) :
    Tendsto (fun t => charFun (P.map (x t)) ξ) atTop (𝓝 (charFun (gaussianReal 0 (D / (2 * a)).toNNReal) ξ)) := by
  simp only [charFun_solution h hG h0 hi hx, charFun_gaussian_centred, noiseVar, if_neg ha.ne']
  rw [Real.coe_toNNReal _ (by positivity)]
  have h1 : Tendsto (fun t : ℝ≥0 => charFun (P.map x₀) (Real.exp (-a * t) * ξ)) atTop (𝓝 1) := by
    have hc : Continuous (charFun (P.map x₀)) := continuous_charFun
    have h2 := (tendsto_exp_neg ha).mul_const ξ
    rw [zero_mul] at h2
    have := (hc.tendsto 0).comp h2
    rw [charFun_zero, probReal_univ] at this
    exact this
  have h3 : Tendsto (fun t => ((Real.exp (-(ouVar a D t * ξ ^ 2 / 2)) : ℝ) : ℂ)) atTop
      (𝓝 ((Real.exp (-(D / (2 * a) * ξ ^ 2 / 2)) : ℝ) : ℂ)) := by
    have hc : Continuous fun r : ℝ => ((Real.exp (-(r * ξ ^ 2 / 2)) : ℝ) : ℂ) := by fun_prop
    exact (hc.tendsto _).comp (tendsto_ouVar ha D)
  simpa using h1.mul h3

/-- KD-S2. Under stability `N(0, D/(2a))` is the only law that the dynamics keep; no moment is assumed. -/
theorem stationary_unique (h : Driving D M P) (hG : IsGaussianProcess M P) (ha : 0 < a) (hD : 0 ≤ D) (h0 : AEMeasurable x₀ P)
    (hi : IndepFun x₀ (fun ω t => M t ω) P) (hx : ∀ᵐ ω ∂P, IsSol a (x₀ ω) (fun u => M u ω) (fun u => x u ω))
    (hs : ∀ t, P.map (x t) = P.map x₀) : P.map x₀ = gaussianReal 0 (D / (2 * a)).toNNReal := by
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  have := tendsto_charFun_solution h hG ha hD h0 hi hx ξ
  simp only [hs] at this
  exact tendsto_nhds_unique tendsto_const_nhds this

theorem aemeasurable_solution (h : Driving D M P) (h0 : AEMeasurable x₀ P)
    (hx : ∀ᵐ ω ∂P, IsSol a (x₀ ω) (fun u => M u ω) (fun u => x u ω)) (t : ℝ≥0) : AEMeasurable (x t) P :=
  (((h0.const_mul _).add (memLp_noisePart h t).aestronglyMeasurable.aemeasurable)).congr (ae_eq_mild h hx t).symm

/-- KD-S3. Convergence in distribution to the stationary law, from every initial law. -/
theorem tendsto_law (h : Driving D M P) (hG : IsGaussianProcess M P) (ha : 0 < a) (hD : 0 ≤ D) (h0 : AEMeasurable x₀ P)
    (hi : IndepFun x₀ (fun ω t => M t ω) P) (hx : ∀ᵐ ω ∂P, IsSol a (x₀ ω) (fun u => M u ω) (fun u => x u ω)) :
    TendstoInDistribution x atTop id (fun _t => P) (gaussianReal 0 (D / (2 * a)).toNNReal) where
  forall_aemeasurable := aemeasurable_solution h h0 hx
  aemeasurable_limit := aemeasurable_id
  tendsto := by
    refine tendsto_of_seq_tendsto fun u hu => ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun ξ => ?_
    have h1 := (tendsto_charFun_solution h hG ha hD h0 hi hx ξ).comp hu
    have h2 : (gaussianReal 0 (D / (2 * a)).toNNReal).map id = gaussianReal 0 (D / (2 * a)).toNNReal := Measure.map_id
    rw [← h2] at h1
    exact h1

/-- Without stability the variance contributed by the noise is at least `D t`. -/
theorem le_noiseVar {a D : ℝ} (ha : a ≤ 0) (hD : 0 ≤ D) (t : ℝ≥0) : D * t ≤ noiseVar a D t := by
  by_cases h00 : a = 0
  · simp [noiseVar, h00]
  have hn : a < 0 := lt_of_le_of_ne ha h00
  rw [noiseVar, if_neg h00, ouVar, le_div_iff_of_neg (by linarith)]
  have := Real.add_one_le_exp (-2 * a * t)
  nlinarith

/-- NC-D04. Without stability (`a ≤ 0`) and with noise (`D > 0`) no law whatever is kept by the dynamics. -/
theorem no_stationary (h : Driving D M P) (hG : IsGaussianProcess M P) (ha : a ≤ 0) (hD : 0 < D) (h0 : AEMeasurable x₀ P)
    (hi : IndepFun x₀ (fun ω t => M t ω) P) (hx : ∀ᵐ ω ∂P, IsSol a (x₀ ω) (fun u => M u ω) (fun u => x u ω)) :
    ¬ ∀ t, P.map (x t) = P.map x₀ := by
  intro hs
  have hv : ∀ t : ℝ≥0, D * t ≤ noiseVar a D t := le_noiseVar ha hD.le
  have hz : ∀ ξ : ℝ, ξ ≠ 0 → charFun (P.map x₀) ξ = 0 := by
    intro ξ hξ
    have hb : ∀ t : ℝ≥0, ‖charFun (P.map x₀) ξ‖ ≤ Real.exp (-(D * ξ ^ 2 / 2 * t)) := by
      intro t
      have e := charFun_solution h hG h0 hi hx t ξ
      rw [hs t] at e
      rw [e, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc _ ≤ 1 * Real.exp (-(noiseVar a D t * ξ ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right (norm_charFun_le_one _) (Real.exp_pos _).le
        _ ≤ _ := by
          rw [one_mul]
          refine Real.exp_le_exp.2 (neg_le_neg ?_)
          have := mul_le_mul_of_nonneg_right (hv t) (sq_nonneg ξ)
          linarith
    have hpos : 0 < D * ξ ^ 2 / 2 := by positivity
    have hl : Tendsto (fun t : ℝ≥0 => Real.exp (-(D * ξ ^ 2 / 2 * t))) atTop (𝓝 0) := by
      simpa only [neg_mul] using tendsto_exp_neg hpos
    exact norm_le_zero_iff.1 (ge_of_tendsto' hl hb)
  have hc : Continuous (charFun (P.map x₀)) := continuous_charFun
  have h1 : Tendsto (charFun (P.map x₀)) (𝓝[≠] 0) (𝓝 1) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using this
  have h2 : Tendsto (charFun (P.map x₀)) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun ξ hξ => (hz ξ hξ).symm)
  exact one_ne_zero (tendsto_nhds_unique h1 h2)

end Law

end RLT.KF001D
