/-
RLT-KF-005, part 6: registered negative controls NC-I01 to NC-I07, as formal counterexamples, and the positive control PC-I.
-/
import RltKf005.Band

namespace RLT.KF005

open MeasureTheory ProbabilityTheory Set Filter Topology RLT.KF004

section Tools
variable {Ω Ω₀ : Type*} [mΩ : MeasurableSpace Ω] [m₀ : MeasurableSpace Ω₀] {P : Measure Ω} {ρ : Measure Ω₀} {s : ℝ → Ω₀ → ℝ}
  {N Y : Span → Ω₀ → ℝ} {Ss S : ℝ → ℝ}

/-- Joint laws along a measure preserving map. -/
theorem jointLaw_comp {φ : Ω → Ω₀} (hφ : MeasurePreserving φ P ρ) (hs : ∀ t, Measurable (s t)) (hY : ∀ I, Measurable (Y I)) :
    jointLaw P (fun t z => s t (φ z)) (fun I z => Y I (φ z)) = jointLaw ρ s Y := by
  unfold jointLaw
  conv_rhs => rw [← hφ.map_eq]
  exact (Measure.map_map ((Measurable.of_eval hs).prodMk (Measurable.of_eval hY)) hφ.measurable).symm

/-- A multiple of a noise is a noise. -/
theorem noise_smul (h : IsNoise ρ N S) (c : ℝ) : IsNoise ρ (fun I ω => c * N I ω) fun ω => c ^ 2 * S ω where
  dens := ⟨h.dens.meas.const_mul _, fun ω => mul_nonneg (sq_nonneg _) (h.dens.nonneg ω), fun ω => by rw [h.dens.even],
    (h.dens.integrable.const_mul (c ^ 2)).congr (Eventually.of_forall fun ω => by simp only [mul_div_assoc])⟩
  meas I := (h.meas I).const_mul c
  gauss := gaussian_of_near h.gauss h.mean fun I => near_of_orth h.memLp ((h.memLp I).const_mul c) fun A _ h0 => by
    have : ∀ ω, A ω * (c * N I ω) = c * (A ω * N I ω) := fun ω => by ring
    simp only [this]
    rw [integral_const_mul, h0, mul_zero]
  mean I := by rw [integral_const_mul, h.mean, mul_zero]
  cov I J := by
    have : ∀ ω, c * N I ω * (c * N J ω) = c ^ 2 * (N I ω * N J ω) := fun ω => by ring
    simp only [this]
    rw [integral_const_mul, h.cov, integral_spec h.dens.meas h.dens.nonneg,
      integral_spec (h.dens.meas.const_mul _) (fun ω => mul_nonneg (sq_nonneg _) (h.dens.nonneg ω)), ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => by ring)

/-- The signal with its sign changed is a signal of the same density. -/
theorem signal_neg (h : IsSignal ρ s Ss) : IsSignal ρ (fun t ω => -s t ω) Ss where
  dens := h.dens
  meas t := (h.meas t).neg
  cont ω := (h.cont ω).neg
  gauss := gaussian_of_near h.gauss h.mean fun t => near_of_orth h.memLp (h.memLp t).neg fun A _ h0 => by
    simp only [mul_neg]
    rw [integral_neg, h0, neg_zero]
  mean t := by rw [integral_neg, h.mean, neg_zero]
  cov t r := by simp only [neg_mul_neg]; exact h.cov t r

/-- The observation itself is a stationary Gaussian noise family, of density `S_s + S`. -/
theorem obs_isNoise (h : Model ρ s N Ss S) : IsNoise ρ (obs s N) fun ω => Ss ω + S ω := by
  have M := moments_of_law h.signal.meas h.obs_measurable h rfl
  refine ⟨M.adm, h.obs_measurable, gaussian_of_near h.gaussian h.mean h.near_obs, M.meanY, fun I J => ?_⟩
  rw [M.gram]
  simp only [spanCas_eq]
  exact integral_hartley M.adm.meas M.adm.nonneg M.adm.even (memLp_spanCos M.adm I) (memLp_spanCos M.adm J) (memLp_spanSin M.adm I)
    (memLp_spanSin M.adm J) (spanCos_neg I) (spanCos_neg J) (spanSin_neg I) (spanSin_neg J)

theorem sint_zero (f : ℝ → ℝ) : sint 0 f = 0 := by
  rw [sint, SignedMeasure.toJordanDecomposition_zero]
  simp

theorem sint_neg (h : SignedMeasure ℝ) (f : ℝ → ℝ) : sint (-h) f = -sint h f := by
  rw [sint, SignedMeasure.toJordanDecomposition_neg]
  simp only [JordanDecomposition.neg_posPart, JordanDecomposition.neg_negPart, sint]
  ring

theorem impulse_ne_zero : (0 : SignedMeasure ℝ) ≠ impulse := fun h => by
  have := sint_impulse fun _ => 1
  rw [← h, sint_zero] at this
  exact zero_ne_one this

theorem impulse_ne_neg : -impulse ≠ impulse := fun h => by
  have := sint_impulse fun _ => 1
  rw [← h, sint_neg, sint_impulse] at this
  norm_num at this

theorem isConv_zero {Y : Span → Ω → ℝ} : IsConv P Y 0 fun _ _ => 0 := fun I =>
  ⟨MemLp.zero, fun A _ => by rw [sint_zero]; simp⟩

theorem isConv_neg {Y : Span → Ω → ℝ} (hY : ∀ I, MemLp (Y I) 2 P) : IsConv P Y (-impulse) fun I ω => -Y I ω := fun I =>
  ⟨(hY I).neg, fun A _ => by rw [sint_neg, sint_impulse]; simp [shift, integral_neg]⟩

end Tools

/-- NC-I01. Without a signal: `h = 0`, causal, and every other hypothesis of Proposition 7.5(2) holds, with densities 1 and 2. `h` is not
`δ`, `D = 1` is not `S_θ₁ - S_θ₂ = -1`, and the ordering of the densities fails. -/
theorem ncI01_no_signal : ∃ (Ω₁ Ω₂ Ω : Type) (_m₁ : MeasurableSpace Ω₁) (_m₂ : MeasurableSpace Ω₂) (_mΩ : MeasurableSpace Ω) (μ₁ : Measure Ω₁)
    (μ₂ : Measure Ω₂) (P : Measure Ω) (s₁ : ℝ → Ω₁ → ℝ) (s₂ : ℝ → Ω₂ → ℝ) (N₁ : Span → Ω₁ → ℝ) (N₂ : Span → Ω₂ → ℝ) (x : ℝ → Ω → ℝ)
    (Y₂ Z n : Span → Ω → ℝ), Model μ₁ s₁ N₁ (fun _ => 0) (fun _ => 1) ∧ Model μ₂ s₂ N₂ (fun _ => 0) (fun _ => 2) ∧
      Realises P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂)) ∧ IsConv P Y₂ 0 Z ∧ IsNoise P n (fun _ => 1) ∧
      (0 : SignedMeasure ℝ) ≠ impulse ∧ (¬ ∀ᵐ _ω : ℝ, (1 : ℝ) = 1 - 2) ∧ ¬ ∀ᵐ _ω : ℝ, (0 : ℝ) ≤ 1 - 2 := by
  obtain ⟨Ω₁, m₁, P₁, N₁, hP₁, h₁⟩ := exists_noise (admissible_const zero_le_one)
  obtain ⟨Ω₂, m₂, P₂, N₂, hP₂, h₂⟩ := exists_noise (admissible_const zero_le_two)
  have M₁ := model_zero h₁
  have M₂ := model_zero h₂
  have m2 : Measurable (fun ω => ((fun _ : ℝ => (0 : ℝ)), KF003.path (obs (fun _ _ => 0) N₂) ω)) := measurable_const.prodMk (Measurable.of_eval M₂.obs_measurable)
  refine ⟨Ω₁, Ω₂, Ω₂ × Ω₁, m₁, m₂, inferInstance, P₁, P₂, P₂.prod P₁, fun _ _ => 0, fun _ _ => 0, N₁, N₂, fun _ _ => 0,
    fun I z => obs (fun _ _ => 0) N₂ I z.1, fun _ _ => 0, fun I z => N₁ I z.2, M₁, M₂, ⟨inferInstance, fun _ => measurable_const,
      fun I => (M₂.obs_measurable I).comp measurable_fst, fun _ => measurable_const, fun I => (h₁.meas I).comp measurable_snd, ?_, ?_, ?_⟩, isConv_zero,
      h₁.comp measurePreserving_snd, impulse_ne_zero, ?_, ?_⟩
  · exact (indepFun_prod (Y := KF003.path N₁) m2 (Measurable.of_eval h₁.meas)).symm
  · exact jointLaw_comp (s := fun _ _ => 0) (measurePreserving_fst (μ := P₂) (ν := P₁)) (fun _ => measurable_const) M₂.obs_measurable
  · have := jointLaw_comp (s := fun _ _ => 0) (measurePreserving_snd (μ := P₂) (ν := P₁)) (fun _ => measurable_const) M₁.obs_measurable
    rw [← this]
    congr 1
    funext I z
    simp [obs]
  · rw [eventually_const]; norm_num
  · rw [eventually_const]; norm_num

/-- The indicator of the band `[-1, 1]`. -/
noncomputable def inBand (ω : ℝ) : ℝ :=
  if |ω| ≤ 1 then 1 else 0

theorem inBand_meas : Measurable inBand := Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const measurable_const

theorem inBand_admissible : Admissible inBand ∧ Admissible fun ω => 1 - inBand ω := by
  have h := admissible_const zero_le_one
  have h01 : ∀ ω, 0 ≤ inBand ω ∧ inBand ω ≤ 1 := fun ω => by unfold inBand; split_ifs <;> norm_num
  have he : ∀ ω, inBand (-ω) = inBand ω := fun ω => by simp [inBand]
  have hi : ∀ g : ℝ → ℝ, Measurable g → (∀ ω, 0 ≤ g ω ∧ g ω ≤ 1) → Integrable fun ω => g ω / (1 + ω ^ 2) := fun g hg hb =>
    h.integrable.mono' (hg.div (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (div_nonneg (hb ω).1 (by positivity))]
      exact div_le_div_of_nonneg_right (hb ω).2 (by positivity))
  exact ⟨⟨inBand_meas, fun ω => (h01 ω).1, he, hi _ inBand_meas h01⟩, ⟨measurable_const.sub inBand_meas, fun ω => sub_nonneg.2 (h01 ω).2,
    fun ω => by rw [he], hi _ (measurable_const.sub inBand_meas) fun ω => ⟨sub_nonneg.2 (h01 ω).2, by linarith [(h01 ω).1]⟩⟩⟩

/-- NC-I02. A nonzero signal with power in the band `[-1, 1]` only, both noises white of density 1. The filter `H = 1` on the band and `0`
outside, plus independent noise of density 1 outside the band, realises `θ₁`: `H = 1` holds where the signal has power, and only there. -/
theorem ncI02_band_gap : ∃ (Ω₁ Ω₂ Ω : Type) (_m₁ : MeasurableSpace Ω₁) (_m₂ : MeasurableSpace Ω₂) (_mΩ : MeasurableSpace Ω) (μ₁ : Measure Ω₁)
    (μ₂ : Measure Ω₂) (P : Measure Ω) (s₁ : ℝ → Ω₁ → ℝ) (s₂ : ℝ → Ω₂ → ℝ) (N₁ : Span → Ω₁ → ℝ) (N₂ : Span → Ω₂ → ℝ) (x : ℝ → Ω → ℝ)
    (Y₂ Z n : Span → Ω → ℝ) (Ss : ℝ → ℝ), (∀ ω, |ω| < 1 → 0 < Ss ω) ∧ (∀ ω, 1 ≤ |ω| → Ss ω = 0) ∧
      Model μ₁ s₁ N₁ Ss (fun _ => 1) ∧ Model μ₂ s₂ N₂ Ss (fun _ => 1) ∧
      Realises P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂)) ∧
      IsFilter P Y₂ (fun ω => Ss ω + 1) (fun ω => (inBand ω : ℂ)) Z ∧ IsNoise P n (fun ω => 1 - inBand ω) ∧
      (¬ ∀ᵐ ω, (inBand ω : ℂ) = 1) ∧ ¬ ∀ᵐ ω, 1 - inBand ω = 1 - 1 := by
  obtain ⟨Ω₀, m₀, P₀, s, hP₀, hs⟩ := exists_band
  obtain ⟨hA, hB⟩ := inBand_admissible
  obtain ⟨Ωa, ma, Pa, A, hPa, ha⟩ := exists_noise hA
  obtain ⟨Ωb, mb, Pb, B, hPb, hb⟩ := exists_noise hB
  -- signal and noise in the band
  have M₀ := model_prod hs ha
  set s' : ℝ → Ω₀ × Ωa → ℝ := fun t z => s t z.1
  set A' : Span → Ω₀ × Ωa → ℝ := fun I z => A I z.2
  set π := P₀.prod Pa
  -- both observations: noise outside the band added
  have M : Model (π.prod Pb) (fun t z => s' t z.1) (fun I z => A' I z.1 + B I z.2) bandDens (fun _ => 1) := by
    have := M₀.add_noise hb
    simpa only [add_sub_cancel] using this
  set Y : Span → (Ω₀ × Ωa) × Ωb → ℝ := obs (fun t z => s' t z.1) (fun I z => A' I z.1 + B I z.2)
  have hY : ∀ I z, Y I z = obs s' A' I z.1 + B I z.2 := fun I z => by simp only [Y, obs]; ring
  have mY := M.obs_measurable
  have ms := M.signal.meas
  have mZ := M₀.obs_measurable
  have hf : MeasurePreserving (Prod.fst : ((Ω₀ × Ωa) × Ωb) × Ωb → (Ω₀ × Ωa) × Ωb) ((π.prod Pb).prod Pb) (π.prod Pb) := measurePreserving_fst
  have hg : MeasurePreserving (fun z : ((Ω₀ × Ωa) × Ωb) × Ωb => (z.1.1, z.2)) ((π.prod Pb).prod Pb) (π.prod Pb) :=
    (measurePreserving_fst (μ := π) (ν := Pb)).prod (MeasurePreserving.id Pb)
  have law2 := jointLaw_comp hf ms mY
  have law1 := jointLaw_comp hg ms mY
  have out : ∀ p : ℝ → Prop, (∀ᵐ ω, p ω) → ∃ ω, 1 < |ω| ∧ p ω := fun p hp => by
    by_contra hcon
    push Not at hcon
    have h0 : volume (Ioo (2 : ℝ) 3) = 0 := measure_mono_null (fun ω hω => hcon ω (by rw [abs_of_pos (by linarith [hω.1])]; linarith [hω.1])) hp
    rw [Real.volume_Ioo] at h0
    norm_num at h0
  refine ⟨(Ω₀ × Ωa) × Ωb, (Ω₀ × Ωa) × Ωb, ((Ω₀ × Ωa) × Ωb) × Ωb, inferInstance, inferInstance, inferInstance, π.prod Pb, π.prod Pb,
    (π.prod Pb).prod Pb, _, _, _, _, fun t z => s' t z.1.1, fun I z => Y I z.1, fun I z => obs s' A' I z.1.1, fun I z => B I z.2, bandDens,
    fun ω => bandDens_in, fun ω => bandDens_out, M, M,
    ⟨inferInstance, fun t => (ms t).comp measurable_fst, fun I => (mY I).comp measurable_fst, fun I => (mZ I).comp (measurable_fst.comp measurable_fst),
      fun I => (hb.meas I).comp measurable_snd, ?_, law2, ?_⟩, ⟨?_, fun I => ?_⟩, hb.comp measurePreserving_snd, fun h => ?_, fun h => ?_⟩
  · exact (indepFun_prod (Y := KF003.path B) ((Measurable.of_eval ms).prodMk (Measurable.of_eval mY)) (Measurable.of_eval hb.meas)).symm
  · rw [← law1]
    congr 1
    funext I z
    exact (hY I (z.1.1, z.2)).symm
  · refine ⟨Complex.measurable_ofReal.comp inBand_meas, fun ω => ?_⟩
    rw [Complex.conj_ofReal]
    simp [inBand]
  · -- the output has the symbol of the interval cut to the band
    have hT : Admissible fun ω => bandDens ω + 1 := bandDens_signal.admissible.add (admissible_const zero_le_one)
    have Mo := moments_of_law (P := (π.prod Pb).prod Pb) (fun t => (ms t).comp measurable_fst) (fun I => (mY I).comp measurable_fst) M law2
    have ho : IsNoise ((π.prod Pb).prod Pb) (fun I z => obs s' A' I z.1.1) fun ω => bandDens ω + inBand ω :=
      (obs_isNoise M₀).comp (measurePreserving_fst.comp hf)
    have hBn : ∀ J, MemLp (fun z : ((Ω₀ × Ωa) × Ωb) × Ωb => B J z.1.2) 2 ((π.prod Pb).prod Pb) := (hb.comp (measurePreserving_snd.comp hf)).memLp
    have hzb : ∀ J, ∫ z, obs s' A' I z.1.1 * B J z.1.2 ∂(π.prod Pb).prod Pb = 0 := fun J => by
      rw [integral_comp_mp hf (f := fun z => obs s' A' I z.1 * B J z.2) (((mZ I).comp measurable_fst).mul ((hb.meas J).comp measurable_snd)),
        integral_prod_mul, hb.mean, mul_zero]
    -- the observation cut to the band has the density `S_s + 1` cut to the band
    have hcut : ∀ ω, inBand ω * (bandDens ω + 1) = bandDens ω + inBand ω := fun ω => by
      by_cases h : |ω| ≤ 1
      · simp [inBand, h]
      · simp [inBand, h, bandDens_out (not_le.1 h).le]
    have hsq : ∀ ω, inBand ω * inBand ω = inBand ω := fun ω => by unfold inBand; split_ifs <;> simp
    have hint : ∀ q : ℝ → ℝ, ∫ ω, inBand ω * q ω ∂spec (fun ω => bandDens ω + 1) = ∫ ω, q ω ∂spec fun ω => bandDens ω + inBand ω := fun q => by
      rw [integral_spec hT.meas hT.nonneg, integral_spec ho.dens.meas ho.dens.nonneg]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only
      rw [← hcut]
      ring
    have e : filtSym (fun ω => (inBand ω : ℂ)) I = fun ω => inBand ω * spanCas I ω := funext fun ω => by
      rw [filtSym, Complex.re_ofReal_mul, Complex.im_ofReal_mul, spanCas_eq]
      simp only [spanFT]
      ring
    rw [e]
    refine sym_of_moments hT Mo.memY Mo.gram (ho.memLp I) ?_ (fun J => ?_) ?_
    · refine (memLp_spanCas hT I).of_le (inBand_meas.aestronglyMeasurable.mul (memLp_spanCas hT I).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
      rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      unfold inBand
      split_ifs <;> simp
    · have a := integral_add ((ho.memLp I).integrable_mul (ho.memLp J)) ((ho.memLp I).integrable_mul (hBn J))
      simp only [Pi.mul_apply] at a
      have e1 : ∀ z : ((Ω₀ × Ωa) × Ωb) × Ωb, obs s' A' I z.1.1 * (Y J ∘ Prod.fst) z
          = obs s' A' I z.1.1 * obs s' A' J z.1.1 + obs s' A' I z.1.1 * B J z.1.2 := fun z => by rw [Function.comp_apply, hY, mul_add]
      simp only [mul_assoc]
      refine (integral_congr_ae (Eventually.of_forall e1)).trans ?_
      rw [a, hzb, add_zero, ho.gram, hint]
    · rw [ho.gram, ← hint]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only
      rw [show inBand ω * spanCas I ω * (inBand ω * spanCas I ω) = inBand ω * inBand ω * (spanCas I ω * spanCas I ω) by ring, hsq]
  · obtain ⟨ω, h1, h2⟩ := out _ h
    simp [inBand, not_le.2 h1] at h2
  · obtain ⟨ω, h1, h2⟩ := out _ h
    simp [inBand, not_le.2 h1] at h2

/-- NC-I03. `n` dependent on the signal: `h = 0` and `n = Y₂`. The joint laws are right, `n` is stationary Gaussian noise, and `h` is
not `δ`. -/
theorem ncI03_dependent_on_signal : ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (s : ℝ → Ω → ℝ) (N : Span → Ω → ℝ)
    (Y₂ Z n : Span → Ω → ℝ) (D : ℝ → ℝ), Model P s N (ouDens 1 1) (fun _ => 1) ∧ jointLaw P s Y₂ = jointLaw P s (obs s N) ∧
      jointLaw P s (fun I ω => Z I ω + n I ω) = jointLaw P s (obs s N) ∧ IsConv P Y₂ 0 Z ∧ IsNoise P n D ∧ (0 : SignedMeasure ℝ) ≠ impulse := by
  obtain ⟨Ω, mΩ, P, s, N, hP, M⟩ := exists_model (lam := 1) (Sig := 1) one_pos zero_le_one (admissible_const zero_le_one)
  refine ⟨Ω, mΩ, P, s, N, obs s N, fun _ _ => 0, obs s N, _, M, rfl, ?_, isConv_zero, obs_isNoise M, impulse_ne_zero⟩
  simp only [zero_add]

/-- NC-I04. `n` independent of the signal and dependent on the observation: `h = δ`, `n = -2N₂`. The joint laws are right, and the density
of `n` is 4 in place of `S_θ₁ - S_θ₂ = 0`. -/
theorem ncI04_dependent_on_observation : ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (s : ℝ → Ω → ℝ) (N n : Span → Ω → ℝ),
    Model P s N (ouDens 1 1) (fun _ => 1) ∧ IndepFun (KF003.path n) (KF003.path s) P ∧
      jointLaw P s (fun I ω => obs s N I ω + n I ω) = jointLaw P s (obs s N) ∧ IsConv P (obs s N) impulse (obs s N) ∧
      IsNoise P n (fun _ => 4) ∧ ¬ ∀ᵐ _ω : ℝ, (4 : ℝ) = 1 - 1 := by
  obtain ⟨Ω, mΩ, P, s, N, hP, M⟩ := exists_model (lam := 1) (Sig := 1) one_pos zero_le_one (admissible_const zero_le_one)
  have hn := noise_smul M.noise (-2)
  have hm := noise_smul M.noise (-1)
  norm_num at hn hm
  have hi : ∀ c : ℝ, IndepFun (KF003.path s) (KF003.path fun I ω => c * N I ω) P := fun c =>
    M.indep.comp (φ := id) (ψ := fun f : Span → ℝ => fun I => c * f I) measurable_id (by fun_prop)
  have M' : Model P s (fun I ω => -1 * N I ω) (ouDens 1 1) (fun _ => 1) := ⟨M.signal, by simpa using hm, hi _⟩
  refine ⟨Ω, mΩ, P, s, N, fun I ω => -2 * N I ω, M, (hi _).symm, ?_, isConv_impulse fun I => (M.near_obs I).1, by simpa using hn, ?_⟩
  · rw [← M'.jointLaw_eq M]
    congr 1
    funext I ω
    simp only [obs]
    ring
  · rw [eventually_const]; norm_num

/-- NC-I05. Separate laws in place of the joint law: `h = -δ`, `n = 0`. The signal and `Y'` have the right laws, one by one, `n` is
independent of everything, and `h` is not `δ`. -/
theorem ncI05_separate_laws : ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (s : ℝ → Ω → ℝ) (N Z n : Span → Ω → ℝ),
    Model P s N (ouDens 1 1) (fun _ => 1) ∧ IndepFun (KF003.path n) (fun ω => (KF003.path s ω, KF003.path (obs s N) ω)) P ∧
      IsConv P (obs s N) (-impulse) Z ∧ IsNoise P n (fun _ => 0) ∧
      P.map (KF003.path fun I ω => Z I ω + n I ω) = P.map (KF003.path (obs s N)) ∧ -impulse ≠ impulse := by
  obtain ⟨Ω, mΩ, P, s, N, hP, M⟩ := exists_model (lam := 1) (Sig := 1) one_pos zero_le_one (admissible_const zero_le_one)
  have hm := noise_smul M.noise (-1)
  have h0 := noise_smul M.noise 0
  norm_num at hm h0
  have M' : Model P (fun t ω => -s t ω) (fun I ω => -1 * N I ω) (ouDens 1 1) (fun _ => 1) :=
    ⟨signal_neg M.signal, by simpa using hm, M.indep.comp (φ := fun f : ℝ → ℝ => fun t => -f t) (ψ := fun f : Span → ℝ => fun I => -1 * f I)
      (by fun_prop) (by fun_prop)⟩
  refine ⟨Ω, mΩ, P, s, N, fun I ω => -obs s N I ω, fun _ _ => 0, M, indepFun_const_left (fun _ : Span => (0 : ℝ)) _,
    isConv_neg fun I => (M.near_obs I).1, by simpa using h0, ?_, impulse_ne_neg⟩
  have e := congrArg (Measure.map Prod.snd) (M'.jointLaw_eq M)
  unfold jointLaw at e
  have a1 := Measure.map_map (μ := P) measurable_snd ((Measurable.of_eval M'.signal.meas).prodMk (Measurable.of_eval M'.obs_measurable))
  have a2 := Measure.map_map (μ := P) measurable_snd ((Measurable.of_eval M.signal.meas).prodMk (Measurable.of_eval M.obs_measurable))
  have e3 : P.map (KF003.path (obs (fun t ω => -s t ω) fun I ω => -1 * N I ω)) = P.map (KF003.path (obs s N)) := a1.symm.trans (e.trans a2)
  rw [← e3]
  congr 1
  funext ω I
  simp only [KF003.path, obs, intervalIntegral.integral_neg]
  ring

/-- NC-I06. "Almost everywhere" cannot be "everywhere": with `H(0) = 2` and `H = 1` elsewhere the operator is still the identity. -/
theorem ncI06_one_frequency {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {s : ℝ → Ω → ℝ} {N : Span → Ω → ℝ} {Ss S : ℝ → ℝ}
    (h : Model P s N Ss S) : IsFilter P (obs s N) (fun ω => Ss ω + S ω) (fun ω => if ω = 0 then 2 else 1) (obs s N) ∧
      ¬ ∀ ω : ℝ, (if ω = 0 then (2 : ℂ) else 1) = 1 := by
  have M := moments_of_law h.signal.meas h.obs_measurable h rfl
  refine ⟨⟨⟨Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const, fun ω => ?_⟩, fun I => ?_⟩, fun h0 => ?_⟩
  · by_cases hω : ω = 0
    · simp only [hω, neg_zero, ite_true]
      exact Complex.ext (by simp) (by simp)
    · simp [hω]
  · have hs := Sym.self M.memY (memLp_spanCas M.adm) I
    have e : spanCas I =ᵐ[spec fun ω => Ss ω + S ω] filtSym (fun ω => if ω = 0 then 2 else 1) I := by
      refine (spec_ac _).ae_le ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := (volume : Measure ℝ)) 0)] with ω hω
      rw [← filtSym_one]
      simp only [filtSym, ite_eq_right (show ¬ω = 0 from hω)]
    exact ⟨hs.1, hs.2.1.ae_eq e, fun A a hA ha h0 => (h0 I).trans (integral_congr_ae (e.mono fun ω hω => by simp only [hω]))⟩
  · have := h0 0
    norm_num at this

/-- PC-I. A strict instance: densities 2 and 1 over an Ornstein-Uhlenbeck signal, `h = δ`, `n` of density 1. -/
theorem pcI_strict : ∃ (Ω₁ Ω₂ Ω : Type) (_m₁ : MeasurableSpace Ω₁) (_m₂ : MeasurableSpace Ω₂) (_mΩ : MeasurableSpace Ω) (μ₁ : Measure Ω₁)
    (μ₂ : Measure Ω₂) (P : Measure Ω) (s₁ : ℝ → Ω₁ → ℝ) (s₂ : ℝ → Ω₂ → ℝ) (N₁ : Span → Ω₁ → ℝ) (N₂ : Span → Ω₂ → ℝ) (x : ℝ → Ω → ℝ)
    (Y₂ Z n : Span → Ω → ℝ), Model μ₁ s₁ N₁ (ouDens 1 1) (fun _ => 2) ∧ Model μ₂ s₂ N₂ (ouDens 1 1) (fun _ => 1) ∧
      Realises P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂)) ∧ IsConv P Y₂ impulse Z ∧ IsNoise P n (fun _ => 1) := by
  obtain ⟨Ω₁, m₁, μ₁, s₁, N₁, hP₁, M₁⟩ := exists_model (lam := 1) (Sig := 1) one_pos zero_le_one (admissible_const zero_le_two)
  obtain ⟨Ω₂, m₂, μ₂, s₂, N₂, hP₂, M₂⟩ := exists_model (lam := 1) (Sig := 1) one_pos zero_le_one (admissible_const zero_le_one)
  obtain ⟨Ω, mΩ, P, x, Y₂, ξ, hP, hx, hY, hξ, hi, l2, l1⟩ := additive_of_dominates M₁ M₂ (Eventually.of_forall fun _ => one_le_two)
  norm_num at hξ
  exact ⟨Ω₁, Ω₂, Ω, m₁, m₂, mΩ, μ₁, μ₂, P, s₁, s₂, N₁, N₂, x, Y₂, Y₂, ξ, M₁, M₂, ⟨hP, hx, hY, hY, hξ.meas, hi, l2, l1⟩,
    isConv_impulse (moments_of_law hx hY M₂ l2).memY, hξ⟩

/-- NC-I07. The difference in the wrong order: for densities 2 and 1 no realisation has noise of density `S_θ₂ - S_θ₁`. PC-I is one. -/
theorem ncI07_reversed {Ω Ω₁ Ω₂ : Type*} [mΩ : MeasurableSpace Ω] [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂] {P : Measure Ω}
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {s₁ : ℝ → Ω₁ → ℝ} {s₂ : ℝ → Ω₂ → ℝ} {N₁ : Span → Ω₁ → ℝ} {N₂ : Span → Ω₂ → ℝ} {x : ℝ → Ω → ℝ}
    {Y₂ Z n : Span → Ω → ℝ} (h₁ : Model μ₁ s₁ N₁ (ouDens 1 1) fun _ => 2) (h₂ : Model μ₂ s₂ N₂ (ouDens 1 1) fun _ => 1)
    (R : Realises P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂))) {h : SignedMeasure ℝ} (hc : IsConv P Y₂ h Z)
    {D : ℝ → ℝ} (hn : IsNoise P n D) : ¬ ∀ᵐ ω, D ω = 1 - 2 := fun hD => by
  obtain ⟨ω, h1, h2⟩ := (hD.and (proposition_7_5_2 h₁ h₂ (Eventually.of_forall (ouDens_pos one_pos one_pos)) R hc hn).2.1).exists
  rw [h1] at h2
  norm_num at h2

end RLT.KF005
