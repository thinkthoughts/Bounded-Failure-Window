/-
RLT-KF-004, part 4: the smoothing error formula of the printed proof (KE-S2) and uniqueness of the joint process law (KE-A2).
-/
import RltKf004.Model

namespace RLT.KF004

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

section Signal
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {s : ℝ → Ω → ℝ} {N : Span → Ω → ℝ} {Ss S : ℝ → ℝ}

theorem measurable_cas : Measurable (Function.uncurry cas) := by
  unfold cas Function.uncurry
  fun_prop

theorem cas_abs_le (a ω : ℝ) : |cas a ω| ≤ 2 := by
  refine (abs_add_le _ _).trans ?_
  linarith [Real.abs_cos_le_one (a * ω), Real.abs_sin_le_one (a * ω)]

theorem memLp_cas (h : SignalDensity Ss) (a : ℝ) : MemLp (cas a) 2 (spec Ss) :=
  have := isFiniteMeasure_spec h
  MemLp.of_bound (measurable_cas.comp measurable_prodMk_left).aestronglyMeasurable 2 (Eventually.of_forall fun ω => cas_abs_le a ω)

theorem integral_cas_mul (h : SignalDensity Ss) (t r : ℝ) :
    ∫ ω, cas t ω * cas r ω ∂spec Ss = ∫ ω, Real.cos ((t - r) * ω) ∂spec Ss := by
  have := isFiniteMeasure_spec h
  have hc : ∀ a : ℝ, MemLp (fun ω => Real.cos (a * ω)) 2 (spec Ss) := fun a =>
    MemLp.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω => Real.abs_cos_le_one _)
  have hs : ∀ a : ℝ, MemLp (fun ω => Real.sin (a * ω)) 2 (spec Ss) := fun a =>
    MemLp.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω => Real.abs_sin_le_one _)
  refine (integral_hartley h.meas h.nonneg h.even (hc t) (hc r) (hs t) (hs r) ?_ ?_ ?_ ?_).trans ?_
  · intro ω; simp
  · intro ω; simp
  · intro ω; simp
  · intro ω; simp
  · exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [sub_mul, Real.cos_sub])

theorem IsSignal.gram (h : IsSignal μ s Ss) (t r : ℝ) : ∫ ω, s t ω * s r ω ∂μ = ∫ ω, cas t ω * cas r ω ∂spec Ss := by
  rw [h.cov, integral_cas_mul h.dens]

theorem IsNoise.gram (h : IsNoise μ N S) (I J : Span) : ∫ ω, N I ω * N J ω ∂μ = ∫ ω, spanCas I ω * spanCas J ω ∂spec S := by
  rw [h.cov]
  simp only [spanCas_eq]
  exact (integral_hartley h.dens.meas h.dens.nonneg h.dens.even (memLp_spanCos h.dens I) (memLp_spanCos h.dens J) (memLp_spanSin h.dens I)
    (memLp_spanSin h.dens J) (spanCos_neg I) (spanCos_neg J) (spanSin_neg I) (spanSin_neg J)).symm

theorem IsSignal.memLp (h : IsSignal μ s Ss) (t : ℝ) : MemLp (s t) 2 μ := memLp_of_gaussian h.gauss t

theorem IsNoise.memLp (h : IsNoise μ N S) (I : Span) : MemLp (N I) 2 μ := memLp_of_gaussian h.gauss I

theorem IsSignal.uncurry (h : IsSignal μ s Ss) : Measurable (Function.uncurry s) := by
  exact (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable h.cont fun t => (h.meas t).stronglyMeasurable).measurable

/-- The symbol calculus applied to the signal: a weighted time integral of the signal and its symbol. -/
theorem IsSignal.sym_weighted (h : IsSignal μ s Ss) (ν : Measure ℝ) [hν : IsFiniteMeasure ν] {k : ℝ → ℝ} (hk : Measurable k) {B : ℝ}
    (hB : ∀ u, |k u| ≤ B) : Sym μ (spec Ss) s cas (fun ω => ∫ u, k u * s u ω ∂ν) (fun ω => ∫ u, k u * cas u ω ∂ν) := by
  have := h.gauss.isProbabilityMeasure
  have := isFiniteMeasure_spec h.dens
  have e : ∀ u, ∫ ω, cas u ω ^ 2 ∂spec Ss = (spec Ss).real univ := fun u => by
    simp only [pow_two]
    rw [integral_cas_mul h.dens]
    simp
  refine Sym.weighted (C := (spec Ss).real univ) h.uncurry measurable_cas (fun u => ⟨h.memLp u, ?_⟩)
    (fun u => ⟨memLp_cas h.dens u, (e u).le⟩) ν hk hB
  simp only [pow_two]
  rw [h.gram, ← e u]
  simp only [pow_two, le_refl]

theorem IsSignal.sym_self (h : IsSignal μ s Ss) (t : ℝ) : Sym μ (spec Ss) s cas (s t) (cas t) :=
  Sym.self h.memLp (memLp_cas h.dens) t

/-- The integral of the signal over an interval has the symbol of that interval. -/
theorem IsSignal.sym_span (h : IsSignal μ s Ss) (I : Span) :
    Sym μ (spec Ss) s cas (fun ω => ∫ u in I.left..I.right, s u ω) (spanCas I) := by
  have hfin : IsFiniteMeasure (volume.restrict (uIoc I.left I.right)) := ⟨by simp [uIoc]⟩
  have h1 := h.sym_weighted (volume.restrict (uIoc I.left I.right)) (k := fun _ => if I.left ≤ I.right then 1 else -1) measurable_const
    (B := 1) (fun u => by split_ifs <;> simp)
  have e : ∀ f : ℝ → ℝ, ∫ u in I.left..I.right, f u = ∫ u in uIoc I.left I.right, (if I.left ≤ I.right then (1 : ℝ) else -1) * f u := fun f => by
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, integral_const_mul, smul_eq_mul]
  have e1 : spanCas I = fun ω => ∫ u in uIoc I.left I.right, (if I.left ≤ I.right then (1 : ℝ) else -1) * cas u ω := funext fun ω => e _
  have e2 : (fun ω => ∫ u in I.left..I.right, s u ω)
      = fun ω => ∫ u in uIoc I.left I.right, (if I.left ≤ I.right then (1 : ℝ) else -1) * s u ω := funext fun ω => e _
  rw [e1, e2]
  exact h1

theorem measurable_span_integral (h : IsSignal μ s Ss) (I : Span) : Measurable fun ω => ∫ u in I.left..I.right, s u ω := by
  have h1 : ∀ J : Set ℝ, Measurable fun ω => ∫ u in J, s u ω := fun J =>
    ((h.uncurry.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := volume.restrict J)).measurable
  exact (h1 _).sub (h1 _)

end Signal

section Joint
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {s : ℝ → Ω → ℝ} {N : Span → Ω → ℝ} {Ss S : ℝ → ℝ}

theorem comb_sumElim {ι κ Ω : Type*} (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ) (c : ι ⊕ κ →₀ ℝ) :
    ∃ (c₁ : ι →₀ ℝ) (c₂ : κ →₀ ℝ), comb (Sum.elim X Y) c = fun ω => comb X c₁ ω + comb Y c₂ ω := by
  refine ⟨c.comapDomain Sum.inl Sum.inl_injective.injOn, c.comapDomain Sum.inr Sum.inr_injective.injOn, funext fun ω => ?_⟩
  have h := Finsupp.sum_sumElim (f₁ := c.comapDomain Sum.inl Sum.inl_injective.injOn) (f₂ := c.comapDomain Sum.inr Sum.inr_injective.injOn)
    (g := fun i r => r * Sum.elim X Y i ω)
  have e : (c.comapDomain Sum.inl Sum.inl_injective.injOn).sumElim (c.comapDomain Sum.inr Sum.inr_injective.injOn) = c := by
    ext (i | i) <;> simp
  rw [e] at h
  exact h

theorem Model.obs_measurable (h : Model μ s N Ss S) (I : Span) : Measurable (obs s N I) :=
  (measurable_span_integral h.signal I).add (h.noise.meas I)

/-- Two independent centred Gaussian families are jointly Gaussian. -/
theorem gaussian_sumElim {ι κ : Type*} {X : ι → Ω → ℝ} {Y : κ → Ω → ℝ} (hX : IsGaussianProcess X μ) (hY : IsGaussianProcess Y μ)
    (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) (hY0 : ∀ i, ∫ ω, Y i ω ∂μ = 0) (hi : IndepFun (KF003.path X) (KF003.path Y) μ) :
    IsGaussianProcess (Sum.elim X Y) μ := by
  have := hX.isProbabilityMeasure
  refine isGaussianProcess_of_comb (by rintro (t | I); exacts [hX.aemeasurable t, hY.aemeasurable I]) fun c => ?_
  obtain ⟨c₁, c₂, e⟩ := comb_sumElim X Y c
  obtain ⟨v₁, h₁⟩ := comb_gaussian hX hX0 c₁
  obtain ⟨v₂, h₂⟩ := comb_gaussian hY hY0 c₂
  have hi' : IndepFun (comb X c₁) (comb Y c₂) μ := by
    refine hi.comp (φ := fun f : ι → ℝ => ∑ i ∈ c₁.support, c₁ i * f i) (ψ := fun f : κ → ℝ => ∑ i ∈ c₂.support, c₂ i * f i) ?_ ?_
    · fun_prop
    · fun_prop
  refine ⟨0 + 0, v₁ + v₂, ?_⟩
  rw [e]
  exact gaussianReal_add_gaussianReal_of_indepFun hi' h₁ h₂

/-- Signal and noise together form one centred Gaussian family. -/
theorem Model.gaussian (h : Model μ s N Ss S) : IsGaussianProcess (Sum.elim s N) μ :=
  gaussian_sumElim h.signal.gauss h.noise.gauss h.signal.mean h.noise.mean h.indep

theorem Model.mean (h : Model μ s N Ss S) (i : ℝ ⊕ Span) : ∫ ω, Sum.elim s N i ω ∂μ = 0 := by
  rcases i with t | I
  exacts [h.signal.mean t, h.noise.mean I]

theorem Model.memLp (h : Model μ s N Ss S) (i : ℝ ⊕ Span) : MemLp (Sum.elim s N i) 2 μ := memLp_of_gaussian h.gaussian i

theorem Model.cross (h : Model μ s N Ss S) (t : ℝ) (I : Span) : ∫ ω, s t ω * N I ω ∂μ = 0 := by
  have hi : IndepFun (s t) (N I) μ := h.indep.comp (φ := fun f : ℝ → ℝ => f t) (ψ := fun f : Span → ℝ => f I) (by fun_prop) (by fun_prop)
  rw [hi.integral_fun_mul_eq_mul_integral (h.signal.meas t).aestronglyMeasurable (h.noise.meas I).aestronglyMeasurable, h.signal.mean, zero_mul]

/-- Functionals of the signal and functionals of the noise are uncorrelated. -/
theorem Model.cross_near (h : Model μ s N Ss S) {A B : Ω → ℝ} (hA : Near μ s A) (hB : Near μ N B) : ∫ ω, A ω * B ω ∂μ = 0 := by
  refine hB.orth h.noise.memLp hA.1 fun I => ?_
  have := hA.orth h.signal.memLp (h.noise.memLp I) fun t => by simpa only [mul_comm] using h.cross t I
  simpa only [mul_comm] using this

theorem Model.near_signal (h : Model μ s N Ss S) {Z : Ω → ℝ} (hZ : Near μ s Z) : Near μ (Sum.elim s N) Z :=
  near_of_orth h.memLp hZ.1 fun _ hA h0 => hZ.orth h.signal.memLp hA fun t => h0 (Sum.inl t)

theorem Model.near_obs (h : Model μ s N Ss S) (I : Span) : Near μ (Sum.elim s N) (obs s N I) := by
  have h1 := (h.signal.sym_span I).near h.signal.memLp
  refine near_of_orth h.memLp (h1.1.add (h.noise.memLp I)) fun A hA h0 => ?_
  have e1 : ∫ ω, A ω * (∫ u in I.left..I.right, s u ω) ∂μ = 0 := h1.orth h.signal.memLp hA fun t => h0 (Sum.inl t)
  have e2 : ∫ ω, A ω * N I ω ∂μ = 0 := h0 (Sum.inr I)
  have e3 := integral_add (hA.integrable_mul h1.1) (hA.integrable_mul (h.noise.memLp I))
  simp only [Pi.mul_apply] at e3
  simp only [obs, mul_add]
  rw [e3, e1, e2, add_zero]

/-- The pointwise identity behind the Wiener filter. -/
theorem complete_square {a b G p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * (G - p) ^ 2 + b * p ^ 2 = a * b / (a + b) * G ^ 2 + (a + b) * (G * (a / (a + b)) - p) ^ 2 := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    simp [h1, h2]
  · field_simp
    ring

/-- KE-S2, general form. The mean-square error of a signal functional with symbol `G`, given the whole path of the observation,
is `∫ G² h dω/2π`, `h = S_s S/(S_s + S)`. -/
theorem Model.mse_eq (h : Model μ s N Ss S) {Z : Ω → ℝ} {G : ℝ → ℝ} (hZ : Sym μ (spec Ss) s cas Z G) :
    KF003.mse μ (KF003.sig (KF003.path (obs s N))) Z = ∫ ω, G ω ^ 2 ∂spec (hdens Ss S) := by
  have := h.signal.gauss.isProbabilityMeasure
  have hs := h.signal.dens
  have hn := h.noise.dens
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsa := hs.admissible
  set T : ℝ → ℝ := fun ω => Ss ω + S ω
  have hT : Admissible T := ⟨hs.meas.add hn.meas, fun ω => add_nonneg (hs.nonneg ω) (hn.nonneg ω), fun ω => by simp only [T, hs.even, hn.even],
    (hsa.integrable.add hn.integrable).congr (Eventually.of_forall fun ω => by simp only [Pi.add_apply, T, add_div])⟩
  have hhm : Measurable (hdens Ss S) := (hs.meas.mul hn.meas).div (hs.meas.add hn.meas)
  have hh0 := hdens_nonneg hs.nonneg hn.nonneg
  have hYm := h.obs_measurable
  have hY2 : ∀ I, MemLp (obs s N I) 2 μ := fun I => (h.near_obs I).1
  have hZn := hZ.near h.signal.memLp
  -- the filter `k = G S_s/(S_s + S)` in `L²((S_s + S) dω)`
  obtain ⟨g, hgm, hgG⟩ : ∃ g : ℝ → ℝ, Measurable g ∧ G =ᵐ[spec Ss] g :=
    ⟨hZ.2.1.aestronglyMeasurable.mk G, hZ.2.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable, hZ.2.1.aestronglyMeasurable.ae_eq_mk⟩
  have hgL : MemLp g 2 (spec Ss) := hZ.2.1.ae_eq hgG
  have hgi : Integrable fun ω => Ss ω / (2 * Real.pi) * g ω ^ 2 := (memLp_spec hs.meas hs.nonneg hgm.aestronglyMeasurable).1 hgL
  set k : ℝ → ℝ := fun ω => g ω * (Ss ω / (Ss ω + S ω))
  have hkm : Measurable k := hgm.mul (hs.meas.div (hs.meas.add hn.meas))
  have hr : ∀ ω, 0 ≤ Ss ω / (Ss ω + S ω) ∧ Ss ω / (Ss ω + S ω) ≤ 1 := fun ω =>
    ⟨div_nonneg (hs.nonneg ω) (hT.nonneg ω), div_le_one_of_le₀ (by linarith [hn.nonneg ω]) (hT.nonneg ω)⟩
  have hkL : MemLp k 2 (spec T) := by
    rw [memLp_spec hT.meas hT.nonneg hkm.aestronglyMeasurable]
    refine hgi.mono' ((hT.meas.div_const _).mul (hkm.pow_const 2)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (hT.nonneg ω) hπ.le) (sq_nonneg _))]
    have e : T ω / (2 * Real.pi) * k ω ^ 2 = Ss ω / (2 * Real.pi) * g ω ^ 2 * (Ss ω / (Ss ω + S ω)) := by
      simp only [T, k]
      rcases (hT.nonneg ω).eq_or_lt with h0 | h0
      · have : Ss ω + S ω = 0 := h0.symm
        simp [this]
      · have : Ss ω + S ω ≠ 0 := h0.ne'
        field_simp
    rw [e]
    exact mul_le_of_le_one_right (mul_nonneg (div_nonneg (hs.nonneg ω) hπ.le) (sq_nonneg _)) (hr ω).2
  -- the error of an arbitrary finite combination of observations
  have hpT : ∀ c : Span →₀ ℝ, MemLp (comb spanCas c) 2 (spec T) := memLp_comb (memLp_spanCas hT)
  have herr : ∀ c : Span →₀ ℝ, ∫ ω, (Z ω - comb (obs s N) c ω) ^ 2 ∂μ
      = ∫ ω, G ω ^ 2 ∂spec (hdens Ss S) + ∫ ω, (k ω - comb spanCas c ω) ^ 2 ∂spec T := by
    intro c
    set J : Span → Ω → ℝ := fun I ω => ∫ u in I.left..I.right, s u ω
    have hJ : Sym μ (spec Ss) s cas (comb J c) (comb spanCas c) := Sym.comb h.signal.sym_span c
    have hD : Sym μ (spec Ss) s cas (fun ω => Z ω - comb J c ω) (fun ω => G ω - comb spanCas c ω) := hZ.sub hJ
    have hNs : Sym μ (spec S) N spanCas (comb N c) (comb spanCas c) :=
      Sym.comb (fun I => Sym.self h.noise.memLp (memLp_spanCas hn) I) c
    have eY : ∀ ω, comb (obs s N) c ω = comb J c ω + comb N c ω := fun ω => by
      simp only [comb, obs, mul_add, Finset.sum_add_distrib, J]
    have e1 := hD.integral_mul h.signal.memLp (memLp_cas hs) h.signal.gram hD
    have e2 := hNs.integral_mul h.noise.memLp (memLp_spanCas hn) h.noise.gram hNs
    have e3 := h.cross_near (hD.near h.signal.memLp) (hNs.near h.noise.memLp)
    have l1 : ∫ ω, (Z ω - comb (obs s N) c ω) ^ 2 ∂μ = ∫ ω, (Z ω - comb J c ω) * (Z ω - comb J c ω) ∂μ
        + ∫ ω, comb N c ω * comb N c ω ∂μ - 2 * ∫ ω, (Z ω - comb J c ω) * comb N c ω ∂μ := by
      have i1 := hD.1.integrable_mul hD.1
      have i2 := hNs.1.integrable_mul hNs.1
      have i3 := (hD.1.integrable_mul hNs.1).const_mul 2
      have a1 := integral_add i1 i2
      have a2 := integral_sub (i1.add i2) i3
      simp only [Pi.mul_apply, Pi.add_apply, integral_const_mul] at a1 a2
      rw [← a1, ← a2]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [eY]
      ring
    rw [l1, e1, e2, e3, mul_zero, sub_zero]
    -- everything as Lebesgue integrals
    have hgG' : ∀ᵐ ω, Ss ω = 0 ∨ G ω = g ω := by
      have := (ae_withDensity_iff (μ := volume) (f := fun ω => ENNReal.ofReal (Ss ω / (2 * Real.pi))) (by have := hs.meas; fun_prop)).1 hgG
      filter_upwards [this] with ω hω
      rcases (hs.nonneg ω).eq_or_lt with h0 | h0
      · exact Or.inl h0.symm
      · exact Or.inr (hω (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity))
    have jp := (memLp_spec hT.meas hT.nonneg (hpT c).aestronglyMeasurable).1 (hpT c)
    have j1 : Integrable fun ω => Ss ω / (2 * Real.pi) * ((G ω - comb spanCas c ω) * (G ω - comb spanCas c ω)) :=
      (integrable_spec hs.meas hs.nonneg).1 (hD.2.1.integrable_mul hD.2.1)
    have j2 : Integrable fun ω => S ω / (2 * Real.pi) * (comb spanCas c ω * comb spanCas c ω) :=
      (integrable_spec hn.meas hn.nonneg).1 (hNs.2.1.integrable_mul hNs.2.1)
    have j4 : Integrable fun ω => T ω / (2 * Real.pi) * (k ω - comb spanCas c ω) ^ 2 :=
      (integrable_spec hT.meas hT.nonneg).1 (hkL.sub (hpT c)).integrable_sq
    have epw : ∀ᵐ ω, Ss ω / (2 * Real.pi) * ((G ω - comb spanCas c ω) * (G ω - comb spanCas c ω))
        + S ω / (2 * Real.pi) * (comb spanCas c ω * comb spanCas c ω)
        = hdens Ss S ω / (2 * Real.pi) * G ω ^ 2 + T ω / (2 * Real.pi) * (k ω - comb spanCas c ω) ^ 2 := by
      filter_upwards [hgG'] with ω hω
      have hsq := complete_square (G := g ω) (p := comb spanCas c ω) (hs.nonneg ω) (hn.nonneg ω)
      rcases hω with h0 | h0
      · simp only [hdens, T, k, h0, zero_mul, zero_div, zero_add, mul_zero, zero_sub]
        ring
      · rw [h0]
        have := congrArg (· / (2 * Real.pi)) hsq
        simp only [hdens, T, k]
        simp only [add_div, mul_div_right_comm] at this ⊢
        linarith [this]
    have j3 : Integrable fun ω => hdens Ss S ω / (2 * Real.pi) * G ω ^ 2 := by
      refine ((j1.add j2).sub j4).congr ?_
      filter_upwards [epw] with ω hω
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith
    rw [integral_spec hs.meas hs.nonneg, integral_spec hn.meas hn.nonneg, integral_spec hhm hh0, integral_spec hT.meas hT.nonneg,
      ← integral_add j1 j2, ← integral_add j3 j4]
    exact integral_congr_ae epw
  -- density of the interval symbols
  have hdense : Near (spec T) spanCas k := by
    set φ : ℝ → ℝ := spanCos ⟨-1, 1⟩
    have hφ0 : ∀ᵐ ω, φ ω ≠ 0 := by
      have hc : ({ω : ℝ | Real.sin ω = 0} ∪ {0}).Countable := by
        refine Set.Countable.union ?_ (countable_singleton _)
        refine (countable_range fun n : ℤ => (n : ℝ) * Real.pi).mono fun ω hω => ?_
        obtain ⟨n, hn'⟩ := Real.sin_eq_zero_iff.1 hω
        exact ⟨n, hn'⟩
      have h0 : ∀ᵐ ω, ω ∉ ({ω : ℝ | Real.sin ω = 0} ∪ {0}) := compl_mem_ae_iff.2 (hc.measure_zero _)
      filter_upwards [h0] with ω hω hφ
      have h1 := mul_spanCos ⟨-1, 1⟩ ω
      simp only [one_mul, neg_mul, Real.sin_neg, sub_neg_eq_add] at h1
      rw [show spanCos ⟨-1, 1⟩ ω = 0 from hφ, mul_zero] at h1
      exact hω (Or.inl (show Real.sin ω = 0 by linarith))
    have hcas : ∀ a ω, cas a ω * φ ω = spanCas ⟨a - 1, a + 1⟩ ω := by
      intro a ω
      have e1 : spanCas ⟨a - 1, a + 1⟩ ω = ∫ v in (-1 : ℝ)..1, cas (v + a) ω := by
        rw [spanCas, intervalIntegral.integral_comp_add_right (fun u => cas u ω)]
        congr 1 <;> ring
      have e2 : ∀ v, cas (v + a) ω = cas a ω * Real.cos (v * ω) + (Real.cos (a * ω) - Real.sin (a * ω)) * Real.sin (v * ω) := fun v => by
        simp only [cas, add_mul, Real.cos_add, Real.sin_add]
        ring
      have e3 : ∫ v in (-1 : ℝ)..1, Real.sin (v * ω) = 0 := by
        have := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) fun v => Real.sin (v * ω)
        simp only [neg_mul, Real.sin_neg, intervalIntegral.integral_neg, neg_neg] at this
        linarith
      rw [e1]
      simp only [e2]
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, e3, mul_zero, add_zero]
      rfl
    have h1 := dense_cas hT.meas hT.nonneg (memLp_spanCos hT _) hφ0 hkL
    refine near_of_orth (memLp_spanCas hT) hkL fun A hA h0 => h1.orth (fun a => ?_) hA fun a => ?_
    · rw [show (fun ω => cas a ω * φ ω) = spanCas ⟨a - 1, a + 1⟩ from funext (hcas a)]
      exact memLp_spanCas hT _
    · rw [← h0 ⟨a - 1, a + 1⟩]
      exact integral_congr_ae (Eventually.of_forall fun ω => congrArg (A ω * ·) (hcas a ω))
  have hc3 : ∀ c : Span →₀ ℝ, KF003.mse μ (KF003.sig (KF003.path (obs s N))) Z ≤ ∫ ω, (Z ω - comb (obs s N) c ω) ^ 2 ∂μ := by
    intro c
    refine KF003.mse_le_of_measurable (Measurable.of_eval hYm).comap_le hZ.1 (memLp_comb hY2 c) ?_
    have : Measurable fun f : Span → ℝ => ∑ I ∈ c.support, c I * f I := by fun_prop
    exact (this.comp (comap_measurable (KF003.path (obs s N)))).stronglyMeasurable
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_of_forall_pos_le_add fun ε hε => ?_)
  · obtain ⟨c, hc⟩ := hdense.2 ε hε
    have := hc3 c
    rw [herr] at this
    linarith
  · obtain ⟨c, hc⟩ := exists_comb_le_mse h.gaussian h.mean h.near_obs hYm (h.near_signal hZn) hε
    rw [herr] at hc
    have : 0 ≤ ∫ ω, (k ω - comb spanCas c ω) ^ 2 ∂spec T := integral_nonneg fun ω => sq_nonneg _
    linarith

theorem memLp_cos (ρ : Measure ℝ) [hρ : IsFiniteMeasure ρ] (a : ℝ) : MemLp (fun ω => Real.cos (a * ω)) 2 ρ :=
  MemLp.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω => Real.abs_cos_le_one _)

theorem memLp_sin (ρ : Measure ℝ) [hρ : IsFiniteMeasure ρ] (a : ℝ) : MemLp (fun ω => Real.sin (a * ω)) 2 ρ :=
  MemLp.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω => Real.abs_sin_le_one _)

/-- `h` is itself the density of an ordinary signal. -/
theorem hdens_signal (hs : SignalDensity Ss) (hn : Admissible S) : SignalDensity (hdens Ss S) where
  meas := (hs.meas.mul hn.meas).div (hs.meas.add hn.meas)
  nonneg := hdens_nonneg hs.nonneg hn.nonneg
  even ω := by simp only [hdens, hs.even, hn.even]
  integrable := hs.integrable.mono' ((hs.meas.mul hn.meas).div (hs.meas.add hn.meas)).aestronglyMeasurable (Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (hdens_nonneg hs.nonneg hn.nonneg ω)]
    exact hdens_le hs.nonneg hn.nonneg ω)

/-- KE-S2 for finite combinations `Z = Σ cᵢ s(tᵢ)`: the error is `∫ |Σ cᵢ e^{i tᵢ ω}|² h dω/2π`. -/
theorem smoothing_error_comb (h : Model μ s N Ss S) (c : ℝ →₀ ℝ) :
    KF003.mse μ (KF003.sig (KF003.path (obs s N))) (comb s c)
      = ∫ ω, ((∑ t ∈ c.support, c t * Real.cos (t * ω)) ^ 2 + (∑ t ∈ c.support, c t * Real.sin (t * ω)) ^ 2) ∂spec (hdens Ss S) := by
  have hh := hdens_signal h.signal.dens h.noise.dens
  have := isFiniteMeasure_spec hh
  rw [h.mse_eq (Sym.comb h.signal.sym_self c)]
  have hc : MemLp (fun ω => ∑ t ∈ c.support, c t * Real.cos (t * ω)) 2 (spec (hdens Ss S)) := 
    memLp_finsetSum _ fun t _ => (memLp_cos _ t).const_mul (c t)
  have hs : MemLp (fun ω => ∑ t ∈ c.support, c t * Real.sin (t * ω)) 2 (spec (hdens Ss S)) := 
    memLp_finsetSum _ fun t _ => (memLp_sin _ t).const_mul (c t)
  have e := integral_hartley hh.meas hh.nonneg hh.even hc hc hs hs (fun ω => by simp) (fun ω => by simp) (fun ω => by simp) (fun ω => by simp)
  simp only [pow_two]
  rw [← e]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [comb, cas, mul_add, Finset.sum_add_distrib]

section Transform
variable {g : ℝ → ℝ}

theorem memLp_transform (hg : Continuous g) (hc : HasCompactSupport g) (ρ : Measure ℝ) [hρ : IsFiniteMeasure ρ] {q : ℝ → ℝ → ℝ}
    (hq : Continuous (Function.uncurry q)) (hq1 : ∀ u ω, |q u ω| ≤ 1) : MemLp (fun ω => ∫ u, g u * q u ω) 2 ρ := by
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hc
  have hm : StronglyMeasurable (fun ω => ∫ u, g u * q u ω) := by
    have : StronglyMeasurable fun z : ℝ × ℝ => g z.2 * q z.2 z.1 :=
      ((hg.comp continuous_snd).mul (hq.comp continuous_swap)).stronglyMeasurable
    exact this.integral_prod_right' (ν := volume)
  refine MemLp.of_bound hm.aestronglyMeasurable (∫ u, |g u|) (Eventually.of_forall fun ω => ?_)
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (Eventually.of_forall fun u => norm_nonneg _) hgi.abs
    (Eventually.of_forall fun u => ?_))
  simp only [norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hq1 u ω)

theorem transform_cas (hg : Continuous g) (hc : HasCompactSupport g) (ω : ℝ) :
    ∫ u, g u * cas u ω = (∫ u, g u * Real.cos (u * ω)) + ∫ u, g u * Real.sin (u * ω) := by
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hc
  have ic : Integrable fun u => g u * Real.cos (u * ω) := hgi.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun u => Real.abs_cos_le_one _)
  have is : Integrable fun u => g u * Real.sin (u * ω) := hgi.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun u => Real.abs_sin_le_one _)
  rw [← integral_add ic is]
  exact integral_congr_ae (Eventually.of_forall fun u => by simp only [cas]; ring)

theorem transform_mul {S : ℝ → ℝ} (hS : SignalDensity S) {f : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (hf : Continuous f)
    (hd : HasCompactSupport f) : ∫ ω, (∫ u, g u * cas u ω) * (∫ u, f u * cas u ω) ∂spec S
      = ∫ ω, ((∫ u, g u * Real.cos (u * ω)) * (∫ u, f u * Real.cos (u * ω))
          + (∫ u, g u * Real.sin (u * ω)) * (∫ u, f u * Real.sin (u * ω))) ∂spec S := by
  have := isFiniteMeasure_spec hS
  have cc : ∀ {k : ℝ → ℝ}, Continuous k → HasCompactSupport k → MemLp (fun ω => ∫ u, k u * Real.cos (u * ω)) 2 (spec S) := fun h1 h2 =>
    memLp_transform h1 h2 _ (q := fun u ω => Real.cos (u * ω)) (by unfold Function.uncurry; fun_prop) fun _ _ => Real.abs_cos_le_one _
  have ss : ∀ {k : ℝ → ℝ}, Continuous k → HasCompactSupport k → MemLp (fun ω => ∫ u, k u * Real.sin (u * ω)) 2 (spec S) := fun h1 h2 =>
    memLp_transform h1 h2 _ (q := fun u ω => Real.sin (u * ω)) (by unfold Function.uncurry; fun_prop) fun _ _ => Real.abs_sin_le_one _
  have e2 := integral_hartley hS.meas hS.nonneg hS.even (cc hg hc) (cc hf hd) (ss hg hc) (ss hf hd) (fun ω => by simp) (fun ω => by simp)
    (fun ω => by simp [integral_neg]) (fun ω => by simp [integral_neg])
  rw [← e2]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [transform_cas hg hc, transform_cas hf hd])

/-- The functional `∫ g(u) s(u) du` and its symbol. -/
theorem IsSignal.sym_test (h : IsSignal μ s Ss) (hg : Continuous g) (hc : HasCompactSupport g) :
    Sym μ (spec Ss) s cas (fun ω => ∫ u, g u * s u ω) (fun ω => ∫ u, g u * cas u ω) := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hg
  have hfin : IsFiniteMeasure (volume.restrict (tsupport g)) := ⟨by simpa using hc.isCompact.measure_lt_top⟩
  have hsym := h.sym_weighted (volume.restrict (tsupport g)) hg.measurable hB
  have e : ∀ f : ℝ → ℝ, ∫ u in tsupport g, g u * f u = ∫ u, g u * f u := fun f =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by rw [image_eq_zero_of_notMem_tsupport hu, zero_mul]
  simpa only [e] using hsym

/-- KE-S1. Cross moments of `∫ g s` and `∫ f s`: `∫ Re(ĝ · conj f̂) S_s dω/2π`. -/
theorem signal_cross_moment (h : IsSignal μ s Ss) {f : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (hf : Continuous f)
    (hd : HasCompactSupport f) : ∫ ω, (∫ u, g u * s u ω) * (∫ u, f u * s u ω) ∂μ
      = ∫ ω, ((∫ u, g u * Real.cos (u * ω)) * (∫ u, f u * Real.cos (u * ω))
          + (∫ u, g u * Real.sin (u * ω)) * (∫ u, f u * Real.sin (u * ω))) ∂spec Ss := by
  rw [(h.sym_test hg hc).integral_mul h.memLp (memLp_cas h.dens) h.gram (h.sym_test hf hd), transform_mul h.dens hg hc hf hd]

/-- KE-S2 as printed: for `Z = ∫ g(u) s(u) du`, `g` continuous of compact support, the error given the whole path of the
observation is `∫ |ĝ(ω)|² h(ω) dω/2π`. -/
theorem smoothing_error_formula (h : Model μ s N Ss S) (hg : Continuous g) (hc : HasCompactSupport g) :
    KF003.mse μ (KF003.sig (KF003.path (obs s N))) (fun ω => ∫ u, g u * s u ω)
      = ∫ ω, ((∫ u, g u * Real.cos (u * ω)) ^ 2 + (∫ u, g u * Real.sin (u * ω)) ^ 2) ∂spec (hdens Ss S) := by
  rw [h.mse_eq (h.signal.sym_test hg hc)]
  simp only [pow_two]
  exact transform_mul (hdens_signal h.signal.dens h.noise.dens) hg hc hg hc

end Transform

/-- The noise family is stationary: moving all intervals by the same amount leaves the joint law unchanged. -/
theorem noise_stationary (h : IsNoise μ N S) (r : ℝ) :
    μ.map (fun ω (I : Span) => N ⟨I.left + r, I.right + r⟩ ω) = μ.map (fun ω (I : Span) => N I ω) := by
  have hc : ∀ (I : Span) ω, spanCos ⟨I.left + r, I.right + r⟩ ω = spanCos I ω * Real.cos (r * ω) - spanSin I ω * Real.sin (r * ω) := fun I ω => by
    have : spanCos ⟨I.left + r, I.right + r⟩ ω = ∫ u in I.left..I.right, Real.cos ((u + r) * ω) :=
      (intervalIntegral.integral_comp_add_right (fun u => Real.cos (u * ω)) r).symm
    rw [this, spanCos, spanSin, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun u _ => by simp only [add_mul, Real.cos_add]
  have hs : ∀ (I : Span) ω, spanSin ⟨I.left + r, I.right + r⟩ ω = spanSin I ω * Real.cos (r * ω) + spanCos I ω * Real.sin (r * ω) := fun I ω => by
    have : spanSin ⟨I.left + r, I.right + r⟩ ω = ∫ u in I.left..I.right, Real.sin ((u + r) * ω) :=
      (intervalIntegral.integral_comp_add_right (fun u => Real.sin (u * ω)) r).symm
    rw [this, spanCos, spanSin, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun u _ => by simp only [add_mul, Real.sin_add]
  refine gaussian_law_eq (X := fun (I : Span) => N ⟨I.left + r, I.right + r⟩) (h.gauss.comp_right fun I : Span => ⟨I.left + r, I.right + r⟩) h.gauss
    (fun I => h.mean _) h.mean (fun I => h.meas _) h.meas fun I J => ?_
  rw [h.cov, h.cov]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [hc, hs]
  linear_combination (spanCos I ω * spanCos J ω + spanSin I ω * spanSin J ω) * Real.sin_sq_add_cos_sq (r * ω)

/-- Covariances of the joint family of signal and observation, in terms of the two densities. -/
theorem Model.joint_cov {ν : Measure Ω} {x : ℝ → Ω → ℝ} {M : Span → Ω → ℝ} (hM : Model ν x M Ss S) (i j : ℝ ⊕ Span) :
    ∫ ω, Sum.elim x (obs x M) i ω * Sum.elim x (obs x M) j ω ∂ν
      = ∫ ω, Sum.elim cas spanCas i ω * Sum.elim cas spanCas j ω ∂spec Ss
        + ∫ ω, Sum.elim (fun _ _ => 0) spanCas i ω * Sum.elim (fun _ _ => 0) spanCas j ω ∂spec S := by
  have hs := hM.signal.dens
  have hx := hM.signal
  set J : ℝ ⊕ Span → Ω → ℝ := Sum.elim x fun I ω => ∫ u in I.left..I.right, x u ω
  set K : ℝ ⊕ Span → Ω → ℝ := Sum.elim (fun _ _ => 0) M
  have hJ : ∀ i, Sym ν (spec Ss) x cas (J i) (Sum.elim cas spanCas i) := by
    rintro (t | I)
    exacts [hx.sym_self t, hx.sym_span I]
  have hK : ∀ i, Sym ν (spec S) M spanCas (K i) (Sum.elim (fun _ _ => 0) spanCas i) := by
    rintro (t | I)
    · exact ⟨MemLp.zero, MemLp.zero, fun A a _ _ _ => by simp [K]⟩
    · exact Sym.self hM.noise.memLp (memLp_spanCas hM.noise.dens) I
  have e : ∀ i ω, Sum.elim x (obs x M) i ω = J i ω + K i ω := by
    rintro (t | I) ω
    · simp [J, K]
    · rfl
  have c1 := hM.cross_near ((hJ i).near hx.memLp) ((hK j).near hM.noise.memLp)
  have c2 := hM.cross_near ((hJ j).near hx.memLp) ((hK i).near hM.noise.memLp)
  rw [← (hJ i).integral_mul hx.memLp (memLp_cas hs) hx.gram (hJ j),
    ← (hK i).integral_mul hM.noise.memLp (memLp_spanCas hM.noise.dens) hM.noise.gram (hK j)]
  have i1 := (hJ i).1.integrable_mul (hJ j).1
  have i2 := (hK i).1.integrable_mul (hK j).1
  have i3 := (hJ i).1.integrable_mul (hK j).1
  have i4 := (hJ j).1.integrable_mul (hK i).1
  have a1 := integral_add i1 i2
  have a2 := integral_add i3 i4
  have a3 := integral_add (i1.add i2) (i3.add i4)
  simp only [Pi.mul_apply, Pi.add_apply] at a1 a2 a3
  rw [a1, a2, c1, c2, add_zero, add_zero] at a3
  rw [← a3]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [e]
  ring

theorem Model.near_joint (hM : Model μ s N Ss S) (i : ℝ ⊕ Span) : Near μ (Sum.elim s N) (Sum.elim s (obs s N) i) := by
  rcases i with t | I
  exacts [near_self (Sum.inl t) hM.memLp, hM.near_obs I]

theorem Model.measurable_joint (hM : Model μ s N Ss S) (i : ℝ ⊕ Span) : Measurable (Sum.elim s (obs s N) i) := by
  rcases i with t | I
  exacts [hM.signal.meas t, hM.obs_measurable I]

/-- KE-A2. The joint process law of signal and observation is determined by the two densities. -/
theorem Model.jointLaw_eq {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {μ' : Measure Ω'} {s' : ℝ → Ω' → ℝ} {N' : Span → Ω' → ℝ}
    (h : Model μ s N Ss S) (h' : Model μ' s' N' Ss S) : jointLaw μ s (obs s N) = jointLaw μ' s' (obs s' N') := by
  have key := gaussian_law_eq (gaussian_of_near h.gaussian h.mean h.near_joint) (gaussian_of_near h'.gaussian h'.mean h'.near_joint)
    (fun i => (h.near_joint i).integral_eq_zero h.gaussian h.mean) (fun i => (h'.near_joint i).integral_eq_zero h'.gaussian h'.mean)
    h.measurable_joint h'.measurable_joint fun i j => by rw [h.joint_cov, h'.joint_cov]
  have hψ : Measurable fun f : ℝ ⊕ Span → ℝ => ((fun t => f (Sum.inl t), fun I => f (Sum.inr I)) : (ℝ → ℝ) × (Span → ℝ)) := by fun_prop
  have hm : Measurable fun ω i => Sum.elim s (obs s N) i ω :=
    Measurable.of_eval h.measurable_joint
  have hm' : Measurable fun ω i => Sum.elim s' (obs s' N') i ω :=
    Measurable.of_eval h'.measurable_joint
  have := congrArg (Measure.map fun f : ℝ ⊕ Span → ℝ => ((fun t => f (Sum.inl t), fun I => f (Sum.inr I)) : (ℝ → ℝ) × (Span → ℝ))) key
  rw [Measure.map_map hψ hm, Measure.map_map hψ hm'] at this
  exact this

end Joint

end RLT.KF004
