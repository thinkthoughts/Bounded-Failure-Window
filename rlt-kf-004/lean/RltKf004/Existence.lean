/-
RLT-KF-004, part 5: existence. A Gaussian noise family for every admissible density (KE-A1), the Ornstein-Uhlenbeck signal on the
whole line (KE-X1, KE-X2), and the model (KE-X3). Independent noise can be added to a model (KE-1, first half).
-/
import RltKf004.Smoothing

namespace RLT.KF004

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

section Noise

/-- Coordinates of a product of standard Gaussian laws: independent standard Gaussian variables, as many as wanted. -/
theorem iid_gaussian (ι : Type) [hι : DecidableEq ι] : IsGaussianProcess (fun (i : ι) (x : ι → ℝ) => x i) (Measure.infinitePi fun _ : ι => gaussianReal 0 1) ∧
    (∀ i : ι, ∫ x : ι → ℝ, x i ∂(Measure.infinitePi fun _ : ι => gaussianReal 0 1) = 0) ∧
    ∀ i j : ι, ∫ x : ι → ℝ, x i * x j ∂(Measure.infinitePi fun _ : ι => gaussianReal 0 1) = if i = j then 1 else 0 := by
  set P := Measure.infinitePi fun _ : ι => gaussianReal 0 1
  have hl : ∀ i : ι, P.map (fun x : ι → ℝ => x i) = gaussianReal 0 1 := fun i => Measure.infinitePi_map_eval _ i
  have hind : iIndepFun (fun (i : ι) (x : ι → ℝ) => x i) P := iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id
  have hg : ∀ i : ι, HasGaussianLaw (fun x : ι → ℝ => x i) P := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, by rw [hl]; infer_instance⟩
  have hm : ∀ i : ι, ∫ x : ι → ℝ, x i ∂P = 0 := fun i => by
    have h := integral_map (μ := P) (φ := fun x : ι → ℝ => x i) (measurable_pi_apply i).aemeasurable (f := fun y : ℝ => y) (by fun_prop)
    rw [← h, hl, integral_id_gaussianReal]
  refine ⟨⟨fun I => ?_⟩, hm, fun i j => ?_⟩
  · exact iIndepFun.hasGaussianLaw (fun i : I => hg i) (hind.precomp Subtype.val_injective)
  · split_ifs with hij
    · subst hij
      have h1 := integral_map (μ := P) (φ := fun x : ι → ℝ => x i) (measurable_pi_apply i).aemeasurable (f := fun y : ℝ => y * y) (by fun_prop)
      rw [← h1, hl]
      have h2 := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h2
      simpa [pow_two] using h2
    · have h1 := (hind.indepFun hij).integral_fun_mul_eq_mul_integral (measurable_pi_apply i).aestronglyMeasurable
        (measurable_pi_apply j).aestronglyMeasurable
      rw [h1, hm, zero_mul]

/-- KE-A1. For every admissible density a Gaussian noise family with that density exists. -/
theorem exists_noise {S : ℝ → ℝ} (hS : Admissible S) :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (N : Span → Ω → ℝ), IsProbabilityMeasure P ∧ IsNoise P N S := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 (spec S))
  set P := Measure.infinitePi fun _ : w => gaussianReal 0 1
  obtain ⟨hG, h0, hc⟩ := iid_gaussian w
  set X : w → (w → ℝ) → ℝ := fun i x => x i
  have hX : ∀ i, MemLp (X i) 2 P := memLp_of_gaussian hG
  have ho : Orthonormal ℝ fun i => (hX i).toLp (X i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_toLp]
    exact hc i j
  set W : Lp ℝ 2 (spec S) →ₗᵢ[ℝ] Lp ℝ 2 P := ho.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry
  have hnear : ∀ {A : (w → ℝ) → ℝ} (hA : MemLp A 2 P), (∀ i, ∫ ω, A ω * X i ω ∂P = 0) → ∀ f, inner ℝ (hA.toLp A) (W f) = 0 := by
    intro A hA h f
    have hs := (ho.orthogonalFamily.hasSum_linearIsometry (b.repr f)).mapL (innerSL ℝ (hA.toLp A))
    refine hs.unique ?_
    convert hasSum_zero using 1
    funext i
    have : inner ℝ (hA.toLp A) ((hX i).toLp (X i)) = 0 := (inner_toLp hA (hX i)).trans (h i)
    simp [LinearIsometry.toSpanSingleton_apply, this]
  set V : Span → Lp ℝ 2 P := fun I => W ((memLp_spanCas hS I).toLp (spanCas I))
  set N : Span → (w → ℝ) → ℝ := fun I => (Lp.memLp (V I)).aestronglyMeasurable.mk (V I)
  have hNm : ∀ I, Measurable (N I) := fun I => (Lp.memLp (V I)).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hNV : ∀ I, V I =ᵐ[P] N I := fun I => (Lp.memLp (V I)).aestronglyMeasurable.ae_eq_mk
  have hNL : ∀ I, MemLp (N I) 2 P := fun I => (Lp.memLp (V I)).ae_eq (hNV I)
  have hNt : ∀ I, (hNL I).toLp (N I) = V I := fun I => by
    rw [← Lp.toLp_coeFn (V I) (Lp.memLp (V I))]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (hNV I).symm
  have hn : ∀ I, Near P X (N I) := fun I => near_of_orth hX (hNL I) fun A hA h => by
    rw [← inner_toLp hA (hNL I), hNt]
    exact hnear hA h _
  refine ⟨w → ℝ, inferInstance, P, N, inferInstance, ⟨hS, hNm, gaussian_of_near hG h0 hn, fun I => (hn I).integral_eq_zero hG h0, fun I J => ?_⟩⟩
  rw [← inner_toLp (hNL I) (hNL J), hNt, hNt, W.inner_map_map, inner_toLp]
  simp only [spanCas_eq]
  exact integral_hartley hS.meas hS.nonneg hS.even (memLp_spanCos hS I) (memLp_spanCos hS J) (memLp_spanSin hS I) (memLp_spanSin hS J)
    (spanCos_neg I) (spanCos_neg J) (spanSin_neg I) (spanSin_neg J)

/-- Only the density up to null sets matters. -/
theorem IsNoise.congr {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {N : Span → Ω → ℝ} {S S' : ℝ → ℝ} (h : IsNoise P N S)
    (hS' : Admissible S') (he : S =ᵐ[volume] S') : IsNoise P N S' where
  dens := hS'
  meas := h.meas
  gauss := h.gauss
  mean := h.mean
  cov I J := by
    have : spec S = spec S' := withDensity_congr_ae (he.mono fun ω hω => by simp only [hω])
    rw [h.cov, this]

theorem Admissible.add {S D : ℝ → ℝ} (hS : Admissible S) (hD : Admissible D) : Admissible fun ω => S ω + D ω where
  meas := hS.meas.add hD.meas
  nonneg ω := add_nonneg (hS.nonneg ω) (hD.nonneg ω)
  even ω := by rw [hS.even, hD.even]
  integrable := (hS.integrable.add hD.integrable).congr (Eventually.of_forall fun ω => by simp only [Pi.add_apply, add_div])

theorem integral_spec_add {S D : ℝ → ℝ} (hS : Admissible S) (hD : Admissible D) {f : ℝ → ℝ} (h1 : Integrable f (spec S))
    (h2 : Integrable f (spec D)) : ∫ ω, f ω ∂spec (fun ω => S ω + D ω) = ∫ ω, f ω ∂spec S + ∫ ω, f ω ∂spec D := by
  have hT := hS.add hD
  rw [integral_spec hT.meas hT.nonneg, integral_spec hS.meas hS.nonneg, integral_spec hD.meas hD.nonneg,
    ← integral_add ((integrable_spec hS.meas hS.nonneg).1 h1) ((integrable_spec hD.meas hD.nonneg).1 h2)]
  exact integral_congr_ae (Eventually.of_forall fun ω => by ring)

/-- A Gaussian family composed with a measure preserving map. -/
theorem gaussian_comp {ι Ω₁ Ω₀ : Type*} [m₁ : MeasurableSpace Ω₁] [m₀ : MeasurableSpace Ω₀] {π : Measure Ω₁} {ρ : Measure Ω₀} {X : ι → Ω₀ → ℝ}
    {φ : Ω₁ → Ω₀} (hφ : MeasurePreserving φ π ρ) (hm : ∀ i, Measurable (X i)) (hX : IsGaussianProcess X ρ) :
    IsGaussianProcess (fun i z => X i (φ z)) π := by
  refine ⟨fun I => ?_⟩
  have hr : Measurable fun ω => I.restrict (X · ω) := Measurable.of_eval fun i => hm i
  refine ⟨(hr.comp hφ.measurable).aemeasurable, ?_⟩
  have := (hX.hasGaussianLaw I).isGaussian_map
  rwa [← hφ.map_eq, Measure.map_map hr hφ.measurable] at this

theorem integral_comp_mp {Ω₁ Ω₀ : Type*} [m₁ : MeasurableSpace Ω₁] [m₀ : MeasurableSpace Ω₀] {π : Measure Ω₁} {ρ : Measure Ω₀} {φ : Ω₁ → Ω₀}
    (hφ : MeasurePreserving φ π ρ) {f : Ω₀ → ℝ} (hf : Measurable f) : ∫ z, f (φ z) ∂π = ∫ ω, f ω ∂ρ := by
  conv_rhs => rw [← hφ.map_eq]
  exact (integral_map hφ.measurable.aemeasurable hf.aestronglyMeasurable).symm

theorem IsNoise.comp {Ω₁ Ω₀ : Type*} [m₁ : MeasurableSpace Ω₁] [m₀ : MeasurableSpace Ω₀] {π : Measure Ω₁} {ρ : Measure Ω₀} {φ : Ω₁ → Ω₀}
    (hφ : MeasurePreserving φ π ρ) {N : Span → Ω₀ → ℝ} {S : ℝ → ℝ} (h : IsNoise ρ N S) : IsNoise π (fun I z => N I (φ z)) S :=
  ⟨h.dens, fun t => (h.meas t).comp hφ.measurable, gaussian_comp hφ h.meas h.gauss, fun t => (integral_comp_mp hφ (h.meas t)).trans (h.mean t),
    fun t r => (integral_comp_mp hφ ((h.meas t).mul (h.meas r))).trans (h.cov t r)⟩

theorem IsSignal.comp {Ω₁ Ω₀ : Type*} [m₁ : MeasurableSpace Ω₁] [m₀ : MeasurableSpace Ω₀] {π : Measure Ω₁} {ρ : Measure Ω₀} {φ : Ω₁ → Ω₀}
    (hφ : MeasurePreserving φ π ρ) {s : ℝ → Ω₀ → ℝ} {Ss : ℝ → ℝ} (h : IsSignal ρ s Ss) : IsSignal π (fun t z => s t (φ z)) Ss :=
  ⟨h.dens, fun t => (h.meas t).comp hφ.measurable, fun z => h.cont (φ z), gaussian_comp hφ h.meas h.gauss,
    fun t => (integral_comp_mp hφ (h.meas t)).trans (h.mean t), fun t r => (integral_comp_mp hφ ((h.meas t).mul (h.meas r))).trans (h.cov t r)⟩

/-- A signal and a noise on a product space, each on its own factor, form a model. -/
theorem model_prod {Ω₁ Ω₂ : Type*} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [h₁ : IsProbabilityMeasure P₁] [h₂ : IsProbabilityMeasure P₂] {s : ℝ → Ω₁ → ℝ} {N : Span → Ω₂ → ℝ} {Ss S : ℝ → ℝ} (hs : IsSignal P₁ s Ss)
    (hN : IsNoise P₂ N S) : Model (P₁.prod P₂) (fun t z => s t z.1) (fun I z => N I z.2) Ss S :=
  ⟨hs.comp measurePreserving_fst, hN.comp measurePreserving_snd,
    indepFun_prod (X := fun ω t => s t ω) (Y := fun ω I => N I ω) (Measurable.of_eval hs.meas) (Measurable.of_eval hN.meas)⟩

/-- Adding an independent noise of density `D` turns a model of density `S` into one of density `S + D`. -/
theorem Model.add_noise {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {s : ℝ → Ω → ℝ}
    {N : Span → Ω → ℝ} {ξ : Span → Ω' → ℝ} {Ss S D : ℝ → ℝ} (h : Model μ s N Ss S) (hξ : IsNoise ν ξ D) :
    Model (μ.prod ν) (fun t z => s t z.1) (fun I z => N I z.1 + ξ I z.2) Ss (fun ω => S ω + D ω) := by
  have hμ := h.signal.gauss.isProbabilityMeasure
  have hν := hξ.gauss.isProbabilityMeasure
  have hfst : MeasurePreserving (Prod.fst : Ω × Ω' → Ω) (μ.prod ν) μ := measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : Ω × Ω' → Ω') (μ.prod ν) ν := measurePreserving_snd
  have icomp1 : ∀ {f : Ω → ℝ}, Measurable f → ∫ z, f z.1 ∂(μ.prod ν) = ∫ ω, f ω ∂μ := fun hf => by
    rw [← hfst.map_eq, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
    rw [hfst.map_eq]
  have icomp2 : ∀ {f : Ω' → ℝ}, Measurable f → ∫ z, f z.2 ∂(μ.prod ν) = ∫ ω, f ω ∂ν := fun hf => by
    rw [← hsnd.map_eq, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
    rw [hsnd.map_eq]
  -- the big family: signal, first noise, added noise
  set X₁ : ℝ ⊕ Span → Ω × Ω' → ℝ := fun i z => Sum.elim s N i z.1
  set X₂ : Span → Ω × Ω' → ℝ := fun I z => ξ I z.2
  have m1 : ∀ i, Measurable (Sum.elim s N i) := by rintro (t | I); exacts [h.signal.meas t, h.noise.meas I]
  have g1 : IsGaussianProcess X₁ (μ.prod ν) := gaussian_comp hfst m1 h.gaussian
  have g2 : IsGaussianProcess X₂ (μ.prod ν) := gaussian_comp hsnd hξ.meas hξ.gauss
  have z1 : ∀ i, ∫ z, X₁ i z ∂(μ.prod ν) = 0 := fun i => (icomp1 (m1 i)).trans (h.mean i)
  have z2 : ∀ I, ∫ z, X₂ I z ∂(μ.prod ν) = 0 := fun I => (icomp2 (hξ.meas I)).trans (hξ.mean I)
  have hi : IndepFun (KF003.path X₁) (KF003.path X₂) (μ.prod ν) :=
    indepFun_prod (X := fun ω i => Sum.elim s N i ω) (Y := fun ω I => ξ I ω) (Measurable.of_eval m1) (Measurable.of_eval hξ.meas)
  have G := gaussian_sumElim g1 g2 z1 z2 hi
  have Z : ∀ i, ∫ z, Sum.elim X₁ X₂ i z ∂(μ.prod ν) = 0 := by rintro (i | I); exacts [z1 i, z2 I]
  have L := memLp_of_gaussian G
  set M : Span → Ω × Ω' → ℝ := fun I z => N I z.1 + ξ I z.2
  have hMn : ∀ I, Near (μ.prod ν) (Sum.elim X₁ X₂) (M I) := fun I => by
    have a := Near.combo L (fun i => near_self i L) (Finsupp.single (Sum.inl (Sum.inr I)) 1 + Finsupp.single (Sum.inr I) 1)
    refine near_of_orth L ((L (Sum.inl (Sum.inr I))).add (L (Sum.inr I))) fun A hA h0 => ?_
    have e := integral_add (hA.integrable_mul (L (Sum.inl (Sum.inr I)))) (hA.integrable_mul (L (Sum.inr I)))
    simp only [Pi.mul_apply] at e
    simp only [M, mul_add]
    refine e.trans ?_
    rw [h0, h0, add_zero]
  have hsn : ∀ t, Near (μ.prod ν) (Sum.elim X₁ X₂) (fun z => s t z.1) := fun t => near_self (Sum.inl (Sum.inl t)) L
  have c12 : ∀ i I, ∫ z, X₁ i z * X₂ I z ∂(μ.prod ν) = 0 := fun i I => by
    have : IndepFun (X₁ i) (X₂ I) (μ.prod ν) := hi.comp (φ := fun f : ℝ ⊕ Span → ℝ => f i) (ψ := fun f : Span → ℝ => f I) (by fun_prop) (by fun_prop)
    rw [this.integral_fun_mul_eq_mul_integral (g1.aemeasurable i).aestronglyMeasurable (g2.aemeasurable I).aestronglyMeasurable, z1, zero_mul]
  have l1 : ∀ i, MemLp (X₁ i) 2 (μ.prod ν) := memLp_of_gaussian g1
  have l2 : ∀ I, MemLp (X₂ I) 2 (μ.prod ν) := memLp_of_gaussian g2
  have hMm : ∀ I, Measurable (M I) := fun I => ((h.noise.meas I).comp measurable_fst).add ((hξ.meas I).comp measurable_snd)
  have hM0 : ∀ I, ∫ z, M I z ∂(μ.prod ν) = 0 := fun I => (hMn I).integral_eq_zero G Z
  have hsig : IsSignal (μ.prod ν) (fun t (z : Ω × Ω') => s t z.1) Ss := by
    refine ⟨h.signal.dens, fun t => (h.signal.meas t).comp measurable_fst, fun z => h.signal.cont z.1, gaussian_comp hfst h.signal.meas h.signal.gauss,
      fun t => (icomp1 (h.signal.meas t)).trans (h.signal.mean t), fun t r => ?_⟩
    rw [← h.signal.cov]
    exact icomp1 ((h.signal.meas t).mul (h.signal.meas r))
  refine ⟨hsig, ⟨h.noise.dens.add hξ.dens, hMm, gaussian_of_near G Z hMn, hM0, fun I J => ?_⟩, ?_⟩
  · have e1 : ∫ z, X₁ (Sum.inr I) z * X₁ (Sum.inr J) z ∂(μ.prod ν) = ∫ ω, N I ω * N J ω ∂μ := icomp1 ((h.noise.meas I).mul (h.noise.meas J))
    have e2 : ∫ z, X₂ I z * X₂ J z ∂(μ.prod ν) = ∫ ω, ξ I ω * ξ J ω ∂ν := icomp2 ((hξ.meas I).mul (hξ.meas J))
    have e3 := c12 (Sum.inr I) J
    have e4 := c12 (Sum.inr J) I
    have i1 := (l1 (Sum.inr I)).integrable_mul (l1 (Sum.inr J))
    have i2 := (l2 I).integrable_mul (l2 J)
    have i3 := (l1 (Sum.inr I)).integrable_mul (l2 J)
    have i4 := (l1 (Sum.inr J)).integrable_mul (l2 I)
    have a1 := integral_add i1 i2
    have a2 := integral_add i3 i4
    have a3 := integral_add (i1.add i2) (i3.add i4)
    simp only [Pi.mul_apply, Pi.add_apply] at a1 a2 a3
    rw [a1, a2, e1, e2, e3, e4, add_zero, add_zero, h.noise.cov, hξ.cov] at a3
    have hj : ∀ {Q : ℝ → ℝ}, Admissible Q → Integrable (fun ω => spanCos I ω * spanCos J ω + spanSin I ω * spanSin J ω) (spec Q) := fun hQ =>
      ((memLp_spanCos hQ I).integrable_mul (memLp_spanCos hQ J)).add ((memLp_spanSin hQ I).integrable_mul (memLp_spanSin hQ J))
    rw [integral_spec_add h.noise.dens hξ.dens (hj h.noise.dens) (hj hξ.dens), ← a3]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [M, X₁, X₂, Sum.elim_inr]
    ring
  · have G' : IsGaussianProcess (Sum.elim (fun t (z : Ω × Ω') => s t z.1) M) (μ.prod ν) :=
      gaussian_of_near G Z (by rintro (t | I); exacts [hsn t, hMn I])
    refine G'.indepFun_of_covariance_eq_zero (fun t => ((h.signal.meas t).comp measurable_fst).aemeasurable) (fun I => (hMm I).aemeasurable) fun t I => ?_
    rw [covariance_eq_sub (hsn t).1 (hMn I).1, hM0, mul_zero, sub_zero]
    have e1 : ∫ z, X₁ (Sum.inl t) z * X₁ (Sum.inr I) z ∂(μ.prod ν) = 0 := (icomp1 ((h.signal.meas t).mul (h.noise.meas I))).trans (h.cross t I)
    have a1 := integral_add ((l1 (Sum.inl t)).integrable_mul (l1 (Sum.inr I))) ((l1 (Sum.inl t)).integrable_mul (l2 I))
    simp only [Pi.mul_apply] at a1
    rw [e1, c12, add_zero] at a1
    rw [← a1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [M, X₁, X₂, Sum.elim_inr, Sum.elim_inl, Pi.mul_apply]
    ring

end Noise

end RLT.KF004
