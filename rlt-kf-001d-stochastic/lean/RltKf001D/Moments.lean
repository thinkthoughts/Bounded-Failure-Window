/-
RLT-KF-001D: first and second moments of the solution, by Fubini, from the covariance of the driving noise alone.
No Gaussian law is used here. Row identifiers: REGISTRATION.md.
-/
import RltKf001D.Pathwise

namespace RLT.KF001D

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

/-- A centred square-integrable noise with covariance `D min(s, t)` and almost surely continuous paths. -/
structure Driving {Ω : Type*} [mΩ : MeasurableSpace Ω] (D : ℝ) (M : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  memLp : ∀ t, MemLp (M t) 2 P
  mean : ∀ t, ∫ ω, M t ω ∂P = 0
  cov : ∀ s t, ∫ ω, M s ω * M t ω ∂P = D * (min s t : ℝ≥0)
  cont : ∀ᵐ ω ∂P, Continuous fun t => M t ω

/-- The noise part of the mild formula: `m(t) - a ∫₀ᵗ e^{-a(t-u)} m(u) du`. -/
noncomputable def noisePart (a : ℝ) (m : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  m t - a * wint a m t

theorem mild_eq (a x₀ : ℝ) (m : ℝ≥0 → ℝ) (t : ℝ≥0) : mild a x₀ m t = Real.exp (-a * t) * x₀ + noisePart a m t := rfl

section Modification
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Auxiliary: a process with almost surely continuous paths agrees, for almost every path and all times, with one that is
measurable at each time and has only continuous paths. -/
theorem exists_continuous_version {M : ℝ≥0 → Ω → ℝ} (hM : ∀ t, AEMeasurable (M t) P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => M t ω) :
    ∃ M' : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (M' t)) ∧ (∀ ω, Continuous fun t => M' t ω) ∧ ∀ᵐ ω ∂P, ∀ t, M' t ω = M t ω := by
  classical
  let q : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  have hS : ∀ᵐ ω ∂P, (Continuous fun t => M t ω) ∧ ∀ n, M (q n) ω = (hM (q n)).mk _ ω :=
    hc.and (ae_all_iff.2 fun n => (hM (q n)).ae_eq_mk)
  let S : Set Ω := {ω | (Continuous fun t => M t ω) ∧ ∀ n, M (q n) ω = (hM (q n)).mk _ ω}
  let T : Set Ω := (toMeasurable P Sᶜ)ᶜ
  have hTm : MeasurableSet T := (measurableSet_toMeasurable _ _).compl
  have hTS : ∀ {ω}, ω ∈ T → ω ∈ S := fun {ω} h => by
    by_contra h'
    exact h (subset_toMeasurable _ _ h')
  have hT0 : ∀ᵐ ω ∂P, ω ∈ T := by
    have h0 : P (toMeasurable P Sᶜ) = 0 := by
      rw [measure_toMeasurable]
      exact hS
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω h using h
  let M' : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ T then M t ω else 0
  have hcont : ∀ ω, Continuous fun t => M' t ω := fun ω => by
    by_cases h : ω ∈ T
    · simpa [M', h] using (hTS h).1
    · simpa [M', h] using continuous_const
  refine ⟨M', fun t => ?_, hcont, ?_⟩
  · have hq : ∀ n, Measurable (M' (q n)) := fun n => by
      have : M' (q n) = fun ω => if ω ∈ T then (hM (q n)).mk _ ω else 0 := by
        funext ω
        by_cases h : ω ∈ T
        · simp [M', h, (hTS h).2 n]
        · simp [M', h]
      rw [this]
      exact Measurable.ite hTm (hM (q n)).measurable_mk measurable_const
    obtain ⟨r, hr⟩ := mem_closure_iff_seq_limit.1 (TopologicalSpace.denseRange_denseSeq ℝ≥0 t)
    refine measurable_of_tendsto_metrizable (f := fun n => M' (r n)) (fun n => ?_)
      (tendsto_pi_nhds.2 fun ω => ((hcont ω).tendsto t).comp hr.2)
    obtain ⟨k, hk⟩ := hr.1 n
    rw [← hk]
    exact hq k
  · filter_upwards [hT0] with ω h t
    simp [M', h]

end Modification

section Fubini
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [hP : IsProbabilityMeasure P] {D a : ℝ} {M : ℝ≥0 → Ω → ℝ}

theorem measurable_joint (hm : ∀ t, Measurable (M t)) (hc : ∀ ω, Continuous fun t => M t ω) :
    Measurable fun p : ℝ × Ω => M p.1.toNNReal p.2 := by
  have : Measurable (Function.uncurry fun (t : ℝ≥0) ω => M t ω) := measurable_uncurry_of_continuous_of_measurable hc hm
  exact this.comp (measurable_real_toNNReal.comp measurable_fst |>.prodMk measurable_snd)

/-- Auxiliary: the noise is square-integrable in time and chance together. -/
theorem memLp_joint (h : Driving D M P) (hm : ∀ t, Measurable (M t)) (hc : ∀ ω, Continuous fun t => M t ω) (t : ℝ≥0) :
    MemLp (fun p : ℝ × Ω => M p.1.toNNReal p.2) 2 ((volume.restrict (Ioc 0 (t : ℝ))).prod P) := by
  have hj := measurable_joint hm hc
  rw [memLp_two_iff_integrable_sq hj.aestronglyMeasurable, integrable_prod_iff (hj.pow_const 2).aestronglyMeasurable]
  refine ⟨.of_forall fun u => (h.memLp u.toNNReal).integrable_sq, ?_⟩
  have : (fun u : ℝ => ∫ ω, ‖M u.toNNReal ω ^ 2‖ ∂P) = fun u => D * (u.toNNReal : ℝ) := by
    funext u
    have := h.cov u.toNNReal u.toNNReal
    rw [min_self] at this
    rw [← this]
    exact integral_congr_ae (.of_forall fun ω => by simp [sq])
  rw [this]
  exact ((by fun_prop : Continuous fun u : ℝ => D * (u.toNNReal : ℝ)).integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-- Auxiliary: Cauchy–Schwarz on `[0, t]`. -/
theorem sq_integral_le {h : ℝ → ℝ} (hh : Continuous h) (t : ℝ≥0) :
    (∫ u in (0 : ℝ)..t, h u) ^ 2 ≤ t * ∫ u in (0 : ℝ)..t, h u ^ 2 := by
  rcases eq_or_lt_of_le t.coe_nonneg with h0 | h0
  · simp [← h0]
  set I := ∫ u in (0 : ℝ)..t, h u with hI
  have hn : 0 ≤ ∫ u in (0 : ℝ)..t, (h u - I / t) ^ 2 :=
    intervalIntegral.integral_nonneg h0.le fun u _ => sq_nonneg _
  have e : ∫ u in (0 : ℝ)..t, (h u - I / t) ^ 2 = (∫ u in (0 : ℝ)..t, h u ^ 2) - 2 * (I / t) * I + (I / t) ^ 2 * t := by
    have i1 : IntervalIntegrable (fun u => h u ^ 2) volume 0 t := (hh.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun u => 2 * (I / t) * h u) volume 0 t := (continuous_const.mul hh).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr (g := fun u => h u ^ 2 - 2 * (I / t) * h u + (I / t) ^ 2) fun u _ => by ring,
      intervalIntegral.integral_add (i1.sub i2) (by simp), intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, ← hI]
    simp
    ring
  rw [e] at hn
  field_simp at hn
  nlinarith

theorem wint_eq_setIntegral (m : ℝ≥0 → ℝ) (t : ℝ≥0) :
    wint a m t = ∫ u in Ioc (0 : ℝ) t, Real.exp (-a * (t - u)) * m u.toNNReal := by
  rw [wint, intervalIntegral.integral_of_le t.coe_nonneg]

theorem bdd_kernel (a : ℝ) (t : ℝ≥0) : ∃ C, ∀ u ∈ Ioc (0 : ℝ) t, ‖Real.exp (-a * (t - u))‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    (f := fun u : ℝ => Real.exp (-a * (t - u))) (by fun_prop)
  exact ⟨C, fun u hu => hC u ⟨hu.1.le, hu.2⟩⟩

theorem memLp_joint_kernel (h : Driving D M P) (hm : ∀ t, Measurable (M t)) (hc : ∀ ω, Continuous fun t => M t ω) (t : ℝ≥0) :
    MemLp (fun p : ℝ × Ω => Real.exp (-a * (t - p.1)) * M p.1.toNNReal p.2) 2 ((volume.restrict (Ioc 0 (t : ℝ))).prod P) := by
  obtain ⟨C, hC⟩ := bdd_kernel a t
  have hk : Measurable fun p : ℝ × Ω => Real.exp (-a * (t - p.1)) := by fun_prop
  refine (memLp_joint h hm hc t).of_le_mul (c := C) (hk.mul (measurable_joint hm hc)).aestronglyMeasurable ?_
  have : ∀ᵐ p ∂((volume.restrict (Ioc 0 (t : ℝ))).prod P), p.1 ∈ Ioc (0 : ℝ) t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [this] with p hp
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ hp) (norm_nonneg _)

/-- Auxiliary: the weighted time integral of the noise is square-integrable. -/
theorem memLp_wint (h : Driving D M P) (hm : ∀ t, Measurable (M t)) (hc : ∀ ω, Continuous fun t => M t ω) (t : ℝ≥0) :
    MemLp (fun ω => wint a (fun u => M u ω) t) 2 P := by
  have hj := memLp_joint_kernel (a := a) h hm hc t
  have hsm : AEStronglyMeasurable (fun ω => wint a (fun u => M u ω) t) P := by
    simp only [wint_eq_setIntegral]
    exact hj.aestronglyMeasurable.prod_swap.integral_prod_right'
  rw [memLp_two_iff_integrable_sq hsm]
  have hi : Integrable (fun ω => ∫ u in Ioc (0 : ℝ) t, (Real.exp (-a * (t - u)) * M u.toNNReal ω) ^ 2) P :=
    hj.integrable_sq.integral_prod_right
  refine (hi.const_mul (t : ℝ)).mono' (hsm.pow 2) (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← intervalIntegral.integral_of_le t.coe_nonneg]
  exact sq_integral_le (h := fun u => Real.exp (-a * (t - u)) * M u.toNNReal ω)
    ((by fun_prop : Continuous fun u : ℝ => Real.exp (-a * (t - u))).mul ((hc ω).comp continuous_real_toNNReal)) t

/-- Auxiliary: Fubini for the weighted integral against a square-integrable variable. -/
theorem integral_mul_wint (h : Driving D M P) (hm : ∀ t, Measurable (M t)) (hc : ∀ ω, Continuous fun t => M t ω) (t : ℝ≥0)
    {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    ∫ ω, Y ω * wint a (fun u => M u ω) t ∂P
      = ∫ u in (0 : ℝ)..t, Real.exp (-a * (t - u)) * ∫ ω, Y ω * M u.toNNReal ω ∂P := by
  have hj := memLp_joint_kernel (a := a) h hm hc t
  have hY' : MemLp (fun p : ℝ × Ω => Y p.2) 2 ((volume.restrict (Ioc 0 (t : ℝ))).prod P) := hY.comp_snd _
  have hi : Integrable (fun p : ℝ × Ω => Y p.2 * (Real.exp (-a * (t - p.1)) * M p.1.toNNReal p.2))
      ((volume.restrict (Ioc 0 (t : ℝ))).prod P) := hY'.integrable_mul hj
  have e := integral_integral_swap (f := fun (u : ℝ) ω => Y ω * (Real.exp (-a * (t - u)) * M u.toNNReal ω)) hi
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  have l : ∀ ω, Y ω * wint a (fun u => M u ω) t
      = ∫ u in Ioc (0 : ℝ) t, Y ω * (Real.exp (-a * (t - u)) * M u.toNNReal ω) := fun ω => by
    rw [wint_eq_setIntegral, integral_const_mul]
  simp only [l]
  rw [← e]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ω => by simp only; ring)

omit hP in
/-- Auxiliary: replacing the noise by its continuous version changes no path, up to a null set. -/
theorem Driving.version (h : Driving D M P) : ∃ M' : ℝ≥0 → Ω → ℝ, Driving D M' P ∧ (∀ t, Measurable (M' t)) ∧
    (∀ ω, Continuous fun t => M' t ω) ∧ ∀ᵐ ω ∂P, ∀ t, M' t ω = M t ω := by
  obtain ⟨M', h1, h2, h3⟩ := exists_continuous_version (fun t => (h.memLp t).aestronglyMeasurable.aemeasurable) h.cont
  have e : ∀ t, M' t =ᵐ[P] M t := fun t => h3.mono fun ω hω => hω t
  refine ⟨M', ⟨fun t => (h.memLp t).ae_eq (e t).symm, fun t => ?_, fun s t => ?_, .of_forall h2⟩, h1, h2, h3⟩
  · rw [integral_congr_ae (e t), h.mean]
  · rw [← h.cov s t]
    exact integral_congr_ae ((e s).mul (e t))

end Fubini

/-! ### Two elementary integrals -/

theorem integral_exp_kernel {a : ℝ} (ha : a ≠ 0) (t p r : ℝ) :
    ∫ u in p..r, Real.exp (-a * (t - u)) = (Real.exp (-a * (t - r)) - Real.exp (-a * (t - p))) / a := by
  have hd : ∀ u ∈ uIcc p r, HasDerivAt (fun u => Real.exp (-a * (t - u)) / a) (Real.exp (-a * (t - u))) u := fun u _ => by
    have h := ((((hasDerivAt_id u).const_sub t).const_mul (-a)).exp).div_const a
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun u : ℝ => Real.exp (-a * (t - u))).intervalIntegrable _ _)]
  ring

/-- `a ∫₀ᵗ e^{-a(t-u)} min(s, u) du` for `0 ≤ s ≤ t`. -/
theorem integral_kernel_min {a : ℝ} (ha : a ≠ 0) {s t : ℝ≥0} (hst : s ≤ t) :
    a * ∫ u in (0 : ℝ)..t, Real.exp (-a * (t - u)) * (min s u.toNNReal : ℝ≥0)
      = s - (Real.exp (-a * (t - s)) - Real.exp (-a * t)) / a := by
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hc : Continuous fun u : ℝ => Real.exp (-a * (t - u)) * ((min s u.toNNReal : ℝ≥0) : ℝ) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (s : ℝ)) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ u in (0 : ℝ)..s, Real.exp (-a * (t - u)) * ((min s u.toNNReal : ℝ≥0) : ℝ)
      = Real.exp (-a * (t - s)) * (s / a - 1 / a ^ 2) + Real.exp (-a * t) / a ^ 2 := by
    rw [intervalIntegral.integral_congr (g := fun u => Real.exp (-a * (t - u)) * u) fun u hu => by
      rw [uIcc_of_le s.coe_nonneg] at hu
      simp only
      rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hu.2), Real.coe_toNNReal u hu.1]]
    have hd : ∀ u ∈ uIcc (0 : ℝ) s, HasDerivAt (fun u => Real.exp (-a * (t - u)) * (u / a - 1 / a ^ 2))
        (Real.exp (-a * (t - u)) * u) u := fun u _ => by
      have h := (((hasDerivAt_id u).const_sub (t : ℝ)).const_mul (-a)).exp.mul (((hasDerivAt_id u).div_const a).sub_const (1 / a ^ 2))
      refine h.congr_deriv ?_
      simp only [id]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u : ℝ => Real.exp (-a * (t - u)) * u).intervalIntegrable _ _)]
    simp only [sub_zero, zero_div, zero_sub]
    ring
  have h2 : ∫ u in (s : ℝ)..t, Real.exp (-a * (t - u)) * ((min s u.toNNReal : ℝ≥0) : ℝ)
      = s * ((1 - Real.exp (-a * (t - s))) / a) := by
    rw [intervalIntegral.integral_congr (g := fun u => s * Real.exp (-a * (t - u))) fun u hu => by
      rw [uIcc_of_le hst'] at hu
      simp only
      rw [min_eq_left (NNReal.le_toNNReal_of_coe_le hu.1), mul_comm],
      intervalIntegral.integral_const_mul, integral_exp_kernel ha]
    simp
  rw [h1, h2]
  field_simp
  ring

/-- `∫₀ᵗ e^{-a(t-u)} (e^{-a(t-u)} - e^{-at}) du`. -/
theorem integral_kernel_sq {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    ∫ u in (0 : ℝ)..t, Real.exp (-a * (t - u)) * (Real.exp (-a * (t - u)) - Real.exp (-a * t))
      = (1 - Real.exp (-a * t) ^ 2) / (2 * a) - Real.exp (-a * t) * (1 - Real.exp (-a * t)) / a := by
  have hd : ∀ u ∈ uIcc (0 : ℝ) t, HasDerivAt
      (fun u => Real.exp (-a * (t - u)) ^ 2 / (2 * a) - Real.exp (-a * t) * Real.exp (-a * (t - u)) / a)
      (Real.exp (-a * (t - u)) * (Real.exp (-a * (t - u)) - Real.exp (-a * t))) u := fun u _ => by
    have h := (((hasDerivAt_id u).const_sub t).const_mul (-a)).exp
    refine (((h.pow 2).div_const (2 * a)).sub ((h.const_mul (Real.exp (-a * t))).div_const a)).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun u : ℝ => Real.exp (-a * (t - u)) * (Real.exp (-a * (t - u)) - Real.exp (-a * t))).intervalIntegrable _ _)]
  simp
  field_simp
  ring

/-! ### Moments of the noise part and of the solution -/

/-- The finite-time variance contributed by the noise, `D (1 - e^{-2at}) / (2a)`. -/
noncomputable def ouVar (a D : ℝ) (t : ℝ≥0) : ℝ :=
  D * (1 - Real.exp (-2 * a * t)) / (2 * a)

/-- The combined noise in the error equation of the relay (Relay.lean). It stands here, after `ouVar`, so that both get the same
generated lemma for the numeral 2 as in the one-file challenge. -/
noncomputable def errorNoise {Ω : Type*} (Sig Pi G : ℝ) (Wp Ws : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => G * (√Pi)⁻¹ * Ws t ω + -√(2 * Sig) * Wp t ω

section Solution
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [hP : IsProbabilityMeasure P] {D a : ℝ} {M : ℝ≥0 → Ω → ℝ}

omit hP in
theorem noisePart_ae {M' : ℝ≥0 → Ω → ℝ} (h : ∀ᵐ ω ∂P, ∀ t, M' t ω = M t ω) (t : ℝ≥0) :
    (fun ω => noisePart a (fun u => M' u ω) t) =ᵐ[P] fun ω => noisePart a (fun u => M u ω) t :=
  h.mono fun ω hω => by
    have : (fun u => M' u ω) = fun u => M u ω := funext hω
    simp only [this]

theorem memLp_noisePart (h : Driving D M P) (t : ℝ≥0) : MemLp (fun ω => noisePart a (fun u => M u ω) t) 2 P := by
  obtain ⟨M', h', hm, hc, he⟩ := h.version
  exact ((h'.memLp t).sub ((memLp_wint h' hm hc t).const_mul a)).ae_eq (noisePart_ae he t)

/-- Auxiliary: the correlation of the noise part with a square-integrable variable. -/
theorem integral_mul_noisePart (h : Driving D M P) (t : ℝ≥0) {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    ∫ ω, Y ω * noisePart a (fun u => M u ω) t ∂P
      = ∫ ω, Y ω * M t ω ∂P - a * ∫ u in (0 : ℝ)..t, Real.exp (-a * (t - u)) * ∫ ω, Y ω * M u.toNNReal ω ∂P := by
  obtain ⟨M', h', hm, hc, he⟩ := h.version
  have e : ∀ u, ∫ ω, Y ω * M u ω ∂P = ∫ ω, Y ω * M' u ω ∂P := fun u =>
    integral_congr_ae (he.mono fun ω hω => by simp only [hω u])
  simp only [e]
  have i1 : Integrable (fun ω => Y ω * M' t ω) P := hY.integrable_mul (h'.memLp t)
  have i2 : Integrable (fun ω => a * (Y ω * wint a (fun u => M' u ω) t)) P :=
    (hY.integrable_mul (memLp_wint h' hm hc t)).const_mul a
  rw [← integral_mul_wint h' hm hc t hY, ← integral_const_mul, ← integral_sub i1 i2]
  refine integral_congr_ae ((noisePart_ae (a := a) he t).mono fun ω hω => ?_)
  simp only at hω ⊢
  rw [← hω, noisePart]
  ring

theorem integral_noisePart (h : Driving D M P) (t : ℝ≥0) : ∫ ω, noisePart a (fun u => M u ω) t ∂P = 0 := by
  have := integral_mul_noisePart (a := a) h t (Y := fun _ => 1) (memLp_const 1)
  simpa [h.mean] using this

/-- Auxiliary: the noise part is uncorrelated with every square-integrable variable that the noise is uncorrelated with. -/
theorem integral_mul_noisePart_eq_zero (h : Driving D M P) (t : ℝ≥0) {Y : Ω → ℝ} (hY : MemLp Y 2 P)
    (h0 : ∀ u, ∫ ω, Y ω * M u ω ∂P = 0) : ∫ ω, Y ω * noisePart a (fun u => M u ω) t ∂P = 0 := by
  simp [integral_mul_noisePart h t hY, h0]

theorem integral_noise_mul_noisePart (h : Driving D M P) (ha : a ≠ 0) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, M s ω * noisePart a (fun u => M u ω) t ∂P = D * (Real.exp (-a * (t - s)) - Real.exp (-a * t)) / a := by
  rw [integral_mul_noisePart h t (h.memLp s)]
  simp only [h.cov]
  rw [min_eq_left hst, intervalIntegral.integral_congr
    (g := fun u => D * (Real.exp (-a * (t - u)) * ((min s u.toNNReal : ℝ≥0) : ℝ))) fun u _ => by simp only; ring,
    intervalIntegral.integral_const_mul]
  linear_combination (-D) * integral_kernel_min ha hst

/-- The second moment of the noise part. -/
theorem integral_noisePart_sq (h : Driving D M P) (ha : a ≠ 0) (t : ℝ≥0) :
    ∫ ω, noisePart a (fun u => M u ω) t ^ 2 ∂P = ouVar a D t := by
  have e := integral_mul_noisePart (a := a) h t (memLp_noisePart (a := a) h t)
  have c : ∀ u : ℝ≥0, ∫ ω, noisePart a (fun u => M u ω) t * M u ω ∂P = ∫ ω, M u ω * noisePart a (fun u => M u ω) t ∂P :=
    fun u => integral_congr_ae (.of_forall fun ω => mul_comm _ _)
  simp only [c, ← sq] at e
  rw [e, integral_noise_mul_noisePart h ha le_rfl, intervalIntegral.integral_congr
    (g := fun u => D / a * (Real.exp (-a * (t - u)) * (Real.exp (-a * (t - u)) - Real.exp (-a * t)))) fun u hu => by
      rw [uIcc_of_le t.coe_nonneg] at hu
      simp only
      rw [integral_noise_mul_noisePart h ha (Real.toNNReal_le_iff_le_coe.2 hu.2), Real.coe_toNNReal u hu.1]
      ring,
    intervalIntegral.integral_const_mul, integral_kernel_sq ha, ouVar]
  have hq : Real.exp (-2 * a * t) = Real.exp (-a * t) ^ 2 := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  rw [hq]
  simp only [sub_self, mul_zero, Real.exp_zero]
  field_simp
  ring

omit hP in
/-- Without a restoring force the noise accumulates: `a = 0` gives `D t`. -/
theorem integral_noisePart_sq_zero (h : Driving D M P) (t : ℝ≥0) :
    ∫ ω, noisePart 0 (fun u => M u ω) t ^ 2 ∂P = D * t := by
  have := h.cov t t
  simpa [noisePart, sq] using this

variable {x₀ : Ω → ℝ} {x : ℝ≥0 → Ω → ℝ}

omit hP in
theorem ae_eq_mild (h : Driving D M P) (hx : ∀ᵐ ω ∂P, IsSol a (x₀ ω) (fun u => M u ω) (fun u => x u ω)) (t : ℝ≥0) :
    x t =ᵐ[P] fun ω => Real.exp (-a * t) * x₀ ω + noisePart a (fun u => M u ω) t := by
  filter_upwards [hx, h.cont] with ω h1 h2
  rw [h1.eq_mild h2, mild_eq]

/-- KD-V1. The mean at time `t`. -/
theorem mean_solution (h : Driving D M P) (h0 : Integrable x₀ P)
    (hx : ∀ᵐ ω ∂P, IsSol a (x₀ ω) (fun u => M u ω) (fun u => x u ω)) (t : ℝ≥0) :
    ∫ ω, x t ω ∂P = Real.exp (-a * t) * ∫ ω, x₀ ω ∂P := by
  rw [integral_congr_ae (ae_eq_mild h hx t), integral_add (h0.const_mul _) ((memLp_noisePart h t).integrable (by norm_num)),
    integral_noisePart h, integral_const_mul, add_zero]

/-- KD-V2. The variance at time `t`, for an initial value uncorrelated with the noise. -/
theorem variance_solution (h : Driving D M P) (ha : a ≠ 0) (h0 : MemLp x₀ 2 P) (hu : ∀ u, ∫ ω, x₀ ω * M u ω ∂P = 0)
    (hx : ∀ᵐ ω ∂P, IsSol a (x₀ ω) (fun u => M u ω) (fun u => x u ω)) (t : ℝ≥0) :
    Var[x t; P] = Real.exp (-2 * a * t) * Var[x₀; P] + ouVar a D t := by
  have hn := memLp_noisePart (a := a) h t
  have hq : Real.exp (-2 * a * t) = Real.exp (-a * t) ^ 2 := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  have hc : cov[fun ω => Real.exp (-a * t) * x₀ ω, fun ω => noisePart a (fun u => M u ω) t; P] = 0 := by
    rw [covariance_const_mul_left, covariance_eq_sub h0 hn, integral_noisePart h]
    have := integral_mul_noisePart_eq_zero (a := a) h t h0 hu
    simp only [Pi.mul_apply, this]
    ring
  rw [variance_congr (ae_eq_mild h hx t)]
  have := variance_add (h0.const_mul (Real.exp (-a * t))) hn
  rw [show (fun ω => Real.exp (-a * t) * x₀ ω + noisePart a (fun u => M u ω) t)
    = (fun ω => Real.exp (-a * t) * x₀ ω) + fun ω => noisePart a (fun u => M u ω) t from rfl, this, hc, variance_const_mul,
    variance_of_integral_eq_zero hn.aestronglyMeasurable.aemeasurable (integral_noisePart h t), hq]
  rw [← integral_noisePart_sq h ha t]
  simp

/-- KD-V3, first part. Under stability the mean decays, whatever the initial value. -/
theorem tendsto_exp_neg (ha : 0 < a) : Tendsto (fun t : ℝ≥0 => Real.exp (-a * t)) atTop (𝓝 0) := by
  have : Tendsto (fun t : ℝ≥0 => a * (t : ℝ)) atTop atTop := (NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop ha
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp this).congr fun t => ?_
  simp [neg_mul]

theorem tendsto_ouVar (ha : 0 < a) (D : ℝ) : Tendsto (ouVar a D) atTop (𝓝 (D / (2 * a))) := by
  have h := tendsto_exp_neg (a := 2 * a) (by linarith)
  have h2 := ((h.const_sub 1).const_mul D).div_const (2 * a)
  simp only [sub_zero, mul_one] at h2
  refine h2.congr fun t => ?_
  rw [ouVar]
  ring_nf

theorem tendsto_mean (h : Driving D M P) (ha : 0 < a) (h0 : Integrable x₀ P)
    (hx : ∀ᵐ ω ∂P, IsSol a (x₀ ω) (fun u => M u ω) (fun u => x u ω)) : Tendsto (fun t => ∫ ω, x t ω ∂P) atTop (𝓝 0) := by
  simp only [mean_solution h h0 hx]
  simpa using (tendsto_exp_neg ha).mul_const (∫ ω, x₀ ω ∂P)

theorem tendsto_variance (h : Driving D M P) (ha : 0 < a) (h0 : MemLp x₀ 2 P) (hu : ∀ u, ∫ ω, x₀ ω * M u ω ∂P = 0)
    (hx : ∀ᵐ ω ∂P, IsSol a (x₀ ω) (fun u => M u ω) (fun u => x u ω)) :
    Tendsto (fun t => Var[x t; P]) atTop (𝓝 (D / (2 * a))) := by
  simp only [variance_solution h ha.ne' h0 hu hx]
  have h1 := (tendsto_exp_neg (a := 2 * a) (by linarith)).mul_const Var[x₀; P]
  rw [zero_mul] at h1
  have := h1.add (tendsto_ouVar ha D)
  rw [zero_add] at this
  refine this.congr fun t => ?_
  ring_nf

end Solution

end RLT.KF001D
