/-
RLT-KF-005, part 3: matching the spectra of the garbled observation (KI-B), the density of the added noise and its sign (KI-N1, KI-N2),
the law of the added noise without any assumption on it (KI-N3), and causality as a conclusion (KI-C).
-/
import RltKf005.Transfer

namespace RLT.KF005

open MeasureTheory ProbabilityTheory Set Filter Topology RLT.KF004
open scoped NNReal ENNReal

section Main
variable {Ω Ω₁ Ω₂ : Type*} [mΩ : MeasurableSpace Ω] [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂] {P : Measure Ω} {μ₁ : Measure Ω₁}
  {μ₂ : Measure Ω₂} {s₁ : ℝ → Ω₁ → ℝ} {s₂ : ℝ → Ω₂ → ℝ} {N₁ : Span → Ω₁ → ℝ} {N₂ : Span → Ω₂ → ℝ} {Ss S₁ S₂ : ℝ → ℝ} {x : ℝ → Ω → ℝ}
  {Y₂ Z n : Span → Ω → ℝ}

/-- The noise is uncorrelated with every linear functional of the observation. -/
theorem noise_orth (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂)
    (G : LinGarbling P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂))) (I J : Span) : ∫ ω, n J ω * Z I ω ∂P = 0 := by
  have M := moments₂ h₂ G.toRealises
  refine (G.linear I).orth M.memY (memLp_noise h₁ G J) fun K => ?_
  have hi : IndepFun (n J) (Y₂ K) P := G.indep.comp (φ := fun f : Span → ℝ => f J) (ψ := fun z : (ℝ → ℝ) × (Span → ℝ) => z.2 K)
    (by fun_prop) (by fun_prop)
  rw [hi.integral_fun_mul_eq_mul_integral (G.meas_n J).aestronglyMeasurable (G.meas_Y K).aestronglyMeasurable, M.meanY, mul_zero]

/-- Covariances of `Y' = Z + n` split. -/
theorem split_cov (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂)
    (G : LinGarbling P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂))) (I J : Span) :
    ∫ ω, spanCas I ω * spanCas J ω ∂spec (fun ω => Ss ω + S₁ ω) = ∫ ω, Z I ω * Z J ω ∂P + ∫ ω, n I ω * n J ω ∂P := by
  have M := moments₁ h₁ G.toRealises
  have mn := memLp_noise h₁ G
  have mz := fun I => (G.linear I).1
  rw [← M.gram]
  have a1 := integral_add ((mz I).integrable_mul (mz J)) ((mn I).integrable_mul (mn J))
  have a2 := integral_add ((mn J).integrable_mul (mz I)) ((mn I).integrable_mul (mz J))
  have a3 := integral_add (((mz I).integrable_mul (mz J)).add ((mn I).integrable_mul (mn J)))
    (((mn J).integrable_mul (mz I)).add ((mn I).integrable_mul (mz J)))
  simp only [Pi.add_apply, Pi.mul_apply] at a1 a2 a3
  rw [a1, a2, noise_orth h₁ h₂ G I J, noise_orth h₁ h₂ G J I, add_zero, add_zero] at a3
  rw [← a3]
  exact integral_congr_ae (Eventually.of_forall fun ω => by ring)

theorem integral_admissible {S : ℝ → ℝ} (hS : Admissible S) (I J : Span) :
    (Integrable fun ω => S ω * (spanCos I ω * spanCos J ω + spanSin I ω * spanSin J ω)) ∧
      ∫ ω, S ω * (spanCos I ω * spanCos J ω + spanSin I ω * spanSin J ω) = 2 * Real.pi * ∫ ω, spanCas I ω * spanCas J ω ∂spec S := by
  have h1 := ((memLp_spanCos hS I).integrable_mul (memLp_spanCos hS J)).add ((memLp_spanSin hS I).integrable_mul (memLp_spanSin hS J))
  have h2 := (integrable_spec hS.meas hS.nonneg).1 h1
  constructor
  · refine (h2.const_mul (2 * Real.pi)).congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, Pi.mul_apply]
    field_simp
  · simp only [spanCas_eq]
    rw [integral_hartley hS.meas hS.nonneg hS.even (memLp_spanCos hS I) (memLp_spanCos hS J) (memLp_spanSin hS I) (memLp_spanSin hS J)
      (spanCos_neg I) (spanCos_neg J) (spanSin_neg I) (spanSin_neg J), integral_spec hS.meas hS.nonneg, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    field_simp

/-- KI-B. Matching the spectra of `Y'`: `S_s + S₁ = |H|² (S_s + S₂) + D` almost everywhere, with no positivity assumption. -/
theorem spectral_balance (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂)
    (R : Realises P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂))) {H : ℝ → ℂ}
    (hH : IsFilter P Y₂ (fun ω => Ss ω + S₂ ω) H Z) {D : ℝ → ℝ} (hn : IsNoise P n D) :
    ∀ᵐ ω, Ss ω + S₁ ω = ‖H ω‖ ^ 2 * (Ss ω + S₂ ω) + D ω := by
  have G := hH.lin h₂ R
  have M₁ := (moments₁ h₁ G.toRealises).adm
  have M := moments₂ h₂ G.toRealises
  have T := M.adm
  have hD := hn.dens
  have hx := memLp_spanCas T
  have en : ∀ I ω, H (-ω) * spanFT I (-ω) = (starRingEnd ℂ) (H ω * spanFT I ω) := fun I ω => by rw [map_mul, hH.1.herm, spanFT_neg]
  have pr : ∀ I J ω, (H ω * spanFT I ω).re * (H ω * spanFT J ω).re + (H ω * spanFT I ω).im * (H ω * spanFT J ω).im
      = ‖H ω‖ ^ 2 * (spanCos I ω * spanCos J ω + spanSin I ω * spanSin J ω) := fun I J ω => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, spanFT]
    ring
  -- the filtered covariances
  have hf : ∀ I J, (Integrable fun ω => ‖H ω‖ ^ 2 * (Ss ω + S₂ ω) * (spanCos I ω * spanCos J ω + spanSin I ω * spanSin J ω)) ∧
      ∫ ω, ‖H ω‖ ^ 2 * (Ss ω + S₂ ω) * (spanCos I ω * spanCos J ω + spanSin I ω * spanSin J ω) = 2 * Real.pi * ∫ ω, Z I ω * Z J ω ∂P := fun I J => by
    obtain ⟨r1, i1⟩ := memLp_parts T.meas T.even hH.1 (hH.2 I).2.1
    obtain ⟨r2, i2⟩ := memLp_parts T.meas T.even hH.1 (hH.2 J).2.1
    have h2 := (integrable_spec T.meas T.nonneg).1 ((r1.integrable_mul r2).add (i1.integrable_mul i2))
    constructor
    · refine (h2.const_mul (2 * Real.pi)).congr (Eventually.of_forall fun ω => ?_)
      simp only [Pi.add_apply, Pi.mul_apply]
      rw [pr]
      field_simp
    · rw [(hH.2 I).integral_mul M.memY hx M.gram (hH.2 J)]
      simp only [filtSym]
      rw [integral_hartley T.meas T.nonneg T.even r1 r2 i1 i2 (fun ω => by rw [en, Complex.conj_re]) (fun ω => by rw [en, Complex.conj_re])
        (fun ω => by rw [en, Complex.conj_im]) (fun ω => by rw [en, Complex.conj_im]), integral_spec T.meas T.nonneg, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [pr]
      field_simp
  have hz := weight_zero (c := fun ω => (Ss ω + S₁ ω) - ‖H ω‖ ^ 2 * (Ss ω + S₂ ω) - D ω)
    (fun ω => by
      have a := M₁.even ω
      have b := T.even ω
      rw [show Ss (-ω) + S₁ (-ω) = _ from a, show Ss (-ω) + S₂ (-ω) = _ from b, hD.even, hH.1.herm, RCLike.norm_conj])
    (fun I => by
      refine (((integral_admissible M₁ I I).1.sub (hf I I).1).sub (integral_admissible hD I I).1).congr (Eventually.of_forall fun ω => ?_)
      simp only [Pi.sub_apply]
      ring)
    fun I J => by
      have a1 := integral_sub (integral_admissible M₁ I J).1 (hf I J).1
      have a2 := integral_sub ((integral_admissible M₁ I J).1.sub (hf I J).1) (integral_admissible hD I J).1
      simp only [Pi.sub_apply] at a2
      simp only [sub_mul]
      rw [a2, a1, (integral_admissible M₁ I J).2, (hf I J).2, (integral_admissible hD I J).2, split_cov h₁ h₂ G I J, ← hn.gram]
      ring
  filter_upwards [hz] with ω hω
  simp only [Pi.zero_apply] at hω
  linarith

/-- KI-N1. A noise that completes a linear garbling has the density `S₁ - S₂`. -/
theorem noise_density (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂) (hpos : ∀ᵐ ω, 0 < Ss ω)
    (G : LinGarbling P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂))) {D : ℝ → ℝ} (hn : IsNoise P n D) :
    ∀ᵐ ω, D ω = S₁ ω - S₂ ω := by
  have M := moments₂ h₂ G.toRealises
  -- the operator is the identity, a filter with transfer function 1
  have hH : IsFilter P Y₂ (fun ω => Ss ω + S₂ ω) (fun _ => 1) Z := by
    refine ⟨⟨measurable_const, fun ω => (map_one _).symm⟩, fun I => ?_⟩
    have hs := Sym.self M.memY (memLp_spanCas M.adm) I
    rw [filtSym_one]
    refine ⟨(G.linear I).1, hs.2.1, fun A a hA ha h0 => ?_⟩
    rw [← hs.2.2 A a hA ha h0]
    exact integral_congr_ae ((linear_part_eq h₁ h₂ hpos G I).mono fun ω hω => by simp only [hω])
  filter_upwards [spectral_balance h₁ h₂ G.toRealises hH hn] with ω hω
  rw [norm_one] at hω
  linarith

/-- KI-N2. The difference `S₁ - S₂` is nonnegative almost everywhere. -/
theorem difference_nonneg (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂) (hpos : ∀ᵐ ω, 0 < Ss ω)
    (G : LinGarbling P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂))) {D : ℝ → ℝ} (hn : IsNoise P n D) :
    ∀ᵐ ω, 0 ≤ S₁ ω - S₂ ω := by
  filter_upwards [noise_density h₁ h₂ hpos G hn] with ω hω
  rw [← hω]
  exact hn.dens.nonneg ω

/-- Changing each observation on a null set leaves the joint process law unchanged. -/
theorem jointLaw_congr [hP : IsProbabilityMeasure P] {Y Y' : Span → Ω → ℝ} (hx : ∀ t, Measurable (x t)) (hY : ∀ I, Measurable (Y I))
    (hY' : ∀ I, Measurable (Y' I)) (h : ∀ I, Y I =ᵐ[P] Y' I) : jointLaw P x Y = jointLaw P x Y' := by
  have hm : ∀ {W : Span → Ω → ℝ}, (∀ I, Measurable (W I)) → ∀ i, Measurable (Sum.elim x W i) := fun hW i => by
    rcases i with t | I
    exacts [hx t, hW I]
  have key : P.map (fun ω i => Sum.elim x Y i ω) = P.map (fun ω i => Sum.elim x Y' i ω) := by
    refine map_eq_of_forall_ae_eq (Measurable.of_eval (hm hY)).aemeasurable (Measurable.of_eval (hm hY')).aemeasurable fun i => ?_
    rcases i with t | I
    exacts [Eventually.of_forall fun _ => rfl, h I]
  have hψ : Measurable fun f : ℝ ⊕ Span → ℝ => ((fun t => f (Sum.inl t), fun I => f (Sum.inr I)) : (ℝ → ℝ) × (Span → ℝ)) := by fun_prop
  have := congrArg (Measure.map fun f : ℝ ⊕ Span → ℝ => ((fun t => f (Sum.inl t), fun I => f (Sum.inr I)) : (ℝ → ℝ) × (Span → ℝ))) key
  have e1 := Measure.map_map (μ := P) hψ (Measurable.of_eval (hm hY))
  have e2 := Measure.map_map (μ := P) hψ (Measurable.of_eval (hm hY'))
  exact e1.symm.trans (this.trans e2)

theorem law_identity (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂) (hpos : ∀ᵐ ω, 0 < Ss ω)
    (G : LinGarbling P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂))) :
    jointLaw P x (fun I ω => Y₂ I ω + n I ω) = jointLaw μ₁ s₁ (obs s₁ N₁) := by
  have := G.prob
  rw [← G.law₁]
  exact jointLaw_congr G.meas_x (fun I => (G.meas_Y I).add (G.meas_n I)) (fun I => (G.meas_Z I).add (G.meas_n I)) fun I =>
    (linear_part_eq h₁ h₂ hpos G I).mono fun ω hω => by simp only [hω]

/-- KI-C. Causality is a conclusion: up to modification the garbled observation is `Y₂ + n`, and that is a causal garbling. -/
theorem garbling_is_causal (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂) (hpos : ∀ᵐ ω, 0 < Ss ω)
    (G : LinGarbling P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂))) :
    (∀ I, (fun ω => Z I ω + n I ω) =ᵐ[P] fun ω => Y₂ I ω + n I ω) ∧
      KF003.CausalGarbling P (KF003.path x) Y₂ (KF003.path n) (fun I ω => Y₂ I ω + n I ω) := by
  refine ⟨fun I => (linear_part_eq h₁ h₂ hpos G I).mono fun ω hω => by simp only [hω],
    Measurable.of_eval G.meas_x, G.meas_Y, Measurable.of_eval G.meas_n, fun I => (G.meas_Y I).add (G.meas_n I), G.indep, fun t => ?_⟩
  refine iSup₂_le fun I hI => ?_
  have a1 : Measurable[KF003.obsField Y₂ (Iic t) ⊔ KF003.sig (KF003.path n)] (Y₂ I) :=
    (comap_measurable (Y₂ I)).mono (le_sup_of_le_left (le_iSup₂_of_le I hI le_rfl)) le_rfl
  have a2 : Measurable[KF003.obsField Y₂ (Iic t) ⊔ KF003.sig (KF003.path n)] (n I) :=
    ((measurable_pi_apply I).comp (comap_measurable (KF003.path n))).mono le_sup_right le_rfl
  exact (a1.add a2).comap_le

end Main

section Law
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- If `A`, `B` are independent and `A`, `A + B` are centred Gaussian, then `B` is centred Gaussian. -/
theorem gaussian_of_sum [hP : IsProbabilityMeasure P] {A B : Ω → ℝ} (hA : Measurable A) (hB : Measurable B) (hi : IndepFun A B P) {a b : ℝ≥0}
    (h1 : P.map A = gaussianReal 0 a) (h2 : P.map (fun ω => A ω + B ω) = gaussianReal 0 b) (hab : a ≤ b) :
    P.map B = gaussianReal 0 (b - a) := by
  have : IsProbabilityMeasure (P.map B) := (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 hP
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have e := congrFun (hi.charFun_map_fun_add_eq_mul hA.aemeasurable hB.aemeasurable) t
  rw [h2, Pi.mul_apply, h1, charFun_gaussianReal, charFun_gaussianReal] at e
  rw [charFun_gaussianReal]
  refine mul_left_cancel₀ (Complex.exp_ne_zero _) (e.symm.trans ?_)
  rw [← Complex.exp_add]
  congr 1
  rw [NNReal.coe_sub hab]
  push_cast
  ring

theorem law_comb {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {μ : Measure Ω'} {s : ℝ → Ω' → ℝ} {N : Span → Ω' → ℝ} {Ss S : ℝ → ℝ} {x : ℝ → Ω → ℝ}
    {Y : Span → Ω → ℝ} (hx : ∀ t, Measurable (x t)) (hY : ∀ I, Measurable (Y I)) (h : Model μ s N Ss S)
    (hl : jointLaw P x Y = jointLaw μ s (obs s N)) (c : Span →₀ ℝ) : ∃ v : ℝ≥0, P.map (comb Y c) = gaussianReal 0 v := by
  obtain ⟨v, hv⟩ := comb_gaussian (gaussian_of_near h.gaussian h.mean h.near_obs)
    (fun I => (h.near_obs I).integral_eq_zero h.gaussian h.mean) c
  refine ⟨v, ?_⟩
  have m1 : Measurable fun ω => (KF003.path x ω, KF003.path Y ω) := (Measurable.of_eval hx).prodMk (Measurable.of_eval hY)
  have m2 : Measurable fun ω => (KF003.path s ω, KF003.path (obs s N) ω) := (Measurable.of_eval h.signal.meas).prodMk (Measurable.of_eval h.obs_measurable)
  have hF : Measurable fun z : (ℝ → ℝ) × (Span → ℝ) => ∑ i ∈ c.support, c i * z.2 i := by fun_prop
  have e1 := Measure.map_map (μ := P) hF m1
  have e2 := Measure.map_map (μ := μ) hF m2
  rw [← hv.map_eq]
  exact e1.symm.trans ((congrArg (Measure.map fun z : (ℝ → ℝ) × (Span → ℝ) => ∑ i ∈ c.support, c i * z.2 i) hl).trans e2)

end Law

section Type0
variable {Ω Ω₁ Ω₂ : Type} [mΩ : MeasurableSpace Ω] [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂] {P : Measure Ω} {μ₁ : Measure Ω₁}
  {μ₂ : Measure Ω₂} {s₁ : ℝ → Ω₁ → ℝ} {s₂ : ℝ → Ω₂ → ℝ} {N₁ : Span → Ω₁ → ℝ} {N₂ : Span → Ω₂ → ℝ} {Ss S₁ S₂ : ℝ → ℝ} {x : ℝ → Ω → ℝ}
  {Y₂ Z n : Span → Ω → ℝ}

/-- KI-N3. With nothing assumed about `n` beyond independence, `n` is a stationary Gaussian noise of density `S₁ - S₂`. -/
theorem noise_law (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂) (hpos : ∀ᵐ ω, 0 < Ss ω)
    (G : LinGarbling P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂))) :
    (∀ᵐ ω, S₂ ω ≤ S₁ ω) ∧ IsNoise P n fun ω => max (S₁ ω - S₂ ω) 0 := by
  have hP := G.prob
  have hl := law_identity h₁ h₂ hpos G
  have hC := (garbling_is_causal h₁ h₂ hpos G).2
  have hdom : ∀ᵐ ω, S₂ ω ≤ S₁ ω := dominates_of_path h₁ h₂ hpos
    (CausalLE.path ⟨Ω, Span → ℝ, mΩ, inferInstance, P, x, Y₂, fun I ω => Y₂ I ω + n I ω, KF003.path n, hP, hC, G.law₂, hl⟩)
  refine ⟨hdom, ?_⟩
  have d₁ := h₁.noise.dens
  have d₂ := h₂.noise.dens
  have M₂ := moments₂ h₂ G.toRealises
  have M₁ := moments₁ h₁ G.toRealises
  have mn := memLp_noise h₁ G
  have hmean : ∀ I, ∫ ω, n I ω ∂P = 0 := fun I => by
    have := integral_add ((G.linear I).1.integrable one_le_two) ((mn I).integrable one_le_two)
    rw [mean_linear h₂ G, zero_add] at this
    rw [← this]
    exact M₁.meanY I
  -- densities
  set D : ℝ → ℝ := fun ω => max (S₁ ω - S₂ ω) 0
  have hD : Admissible D := by
    refine ⟨(d₁.meas.sub d₂.meas).max measurable_const, fun ω => le_max_right _ _, fun ω => by simp only [D, d₁.even, d₂.even], ?_⟩
    refine d₁.integrable.mono' (((d₁.meas.sub d₂.meas).max measurable_const).div (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (le_max_right _ _) (by positivity))]
    refine div_le_div_of_nonneg_right (max_le ?_ (d₁.nonneg ω)) (by positivity)
    linarith [d₂.nonneg ω]
  refine ⟨hD, G.meas_n, ?_, hmean, fun I J => ?_⟩
  · refine isGaussianProcess_of_comb (fun I => (G.meas_n I).aemeasurable) fun c => ?_
    obtain ⟨a, ha⟩ := law_comb G.meas_x G.meas_Y h₂ G.law₂ c
    obtain ⟨b, hb⟩ := law_comb G.meas_x (Y := fun I ω => Y₂ I ω + n I ω) (fun I => (G.meas_Y I).add (G.meas_n I)) h₁ hl c
    have mA : Measurable (comb Y₂ c) := by unfold comb; exact Finset.measurable_fun_sum _ fun i _ => (G.meas_Y i).const_mul _
    have mB : Measurable (comb n c) := by unfold comb; exact Finset.measurable_fun_sum _ fun i _ => (G.meas_n i).const_mul _
    have hi : IndepFun (comb Y₂ c) (comb n c) P := (G.indep.comp (φ := fun f : Span → ℝ => ∑ i ∈ c.support, c i * f i)
      (ψ := fun z : (ℝ → ℝ) × (Span → ℝ) => ∑ i ∈ c.support, c i * z.2 i) (by fun_prop) (by fun_prop)).symm
    have es : comb (fun I ω => Y₂ I ω + n I ω) c = fun ω => comb Y₂ c ω + comb n c ω := by
      funext ω; simp only [comb, mul_add, Finset.sum_add_distrib]
    rw [es] at hb
    have lA : MemLp (comb Y₂ c) 2 P := memLp_comb M₂.memY c
    have lB : MemLp (comb n c) 2 P := memLp_comb mn c
    have vA : Var[comb Y₂ c; P] = a := by rw [← variance_id_map mA.aemeasurable, ha, variance_id_gaussianReal]
    have vS : Var[fun ω => comb Y₂ c ω + comb n c ω; P] = b := by
      rw [← variance_id_map (X := fun ω => comb Y₂ c ω + comb n c ω) (mA.add mB).aemeasurable, hb, variance_id_gaussianReal]
    have hab : a ≤ b := by
      have := hi.variance_fun_add lA lB
      rw [vS, vA] at this
      have h0 := variance_nonneg (comb n c) P
      exact_mod_cast (by linarith : (a : ℝ) ≤ b)
    exact ⟨0, b - a, gaussian_of_sum mA mB hi ha hb hab⟩
  · have e1 := split_cov h₁ h₂ G I J
    have e2 : ∫ ω, Z I ω * Z J ω ∂P = ∫ ω, spanCas I ω * spanCas J ω ∂spec (fun ω => Ss ω + S₂ ω) := by
      rw [← M₂.gram]
      refine integral_congr_ae ?_
      filter_upwards [linear_part_eq h₁ h₂ hpos G I, linear_part_eq h₁ h₂ hpos G J] with ω a b
      rw [a, b]
    rw [e2] at e1
    have a1 := integral_admissible M₁.adm I J
    have a2 := integral_admissible M₂.adm I J
    have a3 := integral_sub a1.1 a2.1
    rw [a1.2, a2.2, e1] at a3
    have hπ : (2 * Real.pi) ≠ 0 := by positivity
    rw [integral_spec hD.meas hD.nonneg]
    have a4 : ∫ ω, D ω / (2 * Real.pi) * (spanCos I ω * spanCos J ω + spanSin I ω * spanSin J ω)
        = (2 * Real.pi)⁻¹ * ∫ ω, ((Ss ω + S₁ ω) * (spanCos I ω * spanCos J ω + spanSin I ω * spanSin J ω)
          - (Ss ω + S₂ ω) * (spanCos I ω * spanCos J ω + spanSin I ω * spanSin J ω)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hdom.mono fun ω hω => ?_)
      simp only [D, max_eq_left (sub_nonneg.2 hω)]
      ring
    rw [a4, a3]
    field_simp
    ring

end Type0

end RLT.KF005
