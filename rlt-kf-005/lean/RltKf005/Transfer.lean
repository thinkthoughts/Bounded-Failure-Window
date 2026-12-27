/-
RLT-KF-005, part 2: the printed argument. Moments read off the joint laws, the cross-spectrum of the signal with the garbled
observation (KI-X1, KI-X2), H = 1 where the signal has power (KI-H1, KI-H2), and the identity of the operator (KI-I).
-/
import RltKf005.Spectra

namespace RLT.KF005

open MeasureTheory ProbabilityTheory Set Filter Topology RLT.KF004

section Moments
variable {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] {P : Measure Ω} {μ : Measure Ω'} {x : ℝ → Ω → ℝ} {Y : Span → Ω → ℝ}
  {s : ℝ → Ω' → ℝ} {N : Span → Ω' → ℝ} {Ss S : ℝ → ℝ}

/-- The second moments that the joint law of signal and observation fixes. -/
structure Moments (P : Measure Ω) (x : ℝ → Ω → ℝ) (Y : Span → Ω → ℝ) (Ss S : ℝ → ℝ) : Prop where
  sig : SignalDensity Ss
  adm : Admissible fun ω => Ss ω + S ω
  memx : ∀ t, MemLp (x t) 2 P
  memY : ∀ I, MemLp (Y I) 2 P
  meanx : ∀ t, ∫ ω, x t ω ∂P = 0
  meanY : ∀ I, ∫ ω, Y I ω ∂P = 0
  cross : ∀ t I, ∫ ω, x t ω * Y I ω ∂P = ∫ ω, cas t ω * spanCas I ω ∂spec Ss
  gram : ∀ I J, ∫ ω, Y I ω * Y J ω ∂P = ∫ ω, spanCas I ω * spanCas J ω ∂spec fun ω => Ss ω + S ω

/-- Expectations of functions of the two paths depend on the joint law only. -/
theorem law_integral (hx : ∀ t, Measurable (x t)) (hY : ∀ I, Measurable (Y I)) (h : Model μ s N Ss S)
    (hl : jointLaw P x Y = jointLaw μ s (obs s N)) {F : (ℝ → ℝ) × (Span → ℝ) → ℝ} (hF : Measurable F) :
    ∫ ω, F (KF003.path x ω, KF003.path Y ω) ∂P = ∫ ω, F (KF003.path s ω, KF003.path (obs s N) ω) ∂μ := by
  have m1 : Measurable fun ω => (KF003.path x ω, KF003.path Y ω) := (Measurable.of_eval hx).prodMk (Measurable.of_eval hY)
  have m2 : Measurable fun ω => (KF003.path s ω, KF003.path (obs s N) ω) := (Measurable.of_eval h.signal.meas).prodMk (Measurable.of_eval h.obs_measurable)
  rw [← integral_map (f := F) m1.aemeasurable hF.aestronglyMeasurable, ← integral_map (f := F) m2.aemeasurable hF.aestronglyMeasurable]
  exact congrArg (fun L => ∫ z, F z ∂L) hl

theorem law_memLp (hx : ∀ t, Measurable (x t)) (hY : ∀ I, Measurable (Y I)) (h : Model μ s N Ss S)
    (hl : jointLaw P x Y = jointLaw μ s (obs s N)) {F : (ℝ → ℝ) × (Span → ℝ) → ℝ} (hF : Measurable F)
    (hm : MemLp (fun ω => F (KF003.path s ω, KF003.path (obs s N) ω)) 2 μ) : MemLp (fun ω => F (KF003.path x ω, KF003.path Y ω)) 2 P := by
  have m1 : Measurable fun ω => (KF003.path x ω, KF003.path Y ω) := (Measurable.of_eval hx).prodMk (Measurable.of_eval hY)
  have m2 : Measurable fun ω => (KF003.path s ω, KF003.path (obs s N) ω) := (Measurable.of_eval h.signal.meas).prodMk (Measurable.of_eval h.obs_measurable)
  have e1 := memLp_map_measure_iff (μ := P) (p := 2) (g := F) hF.aestronglyMeasurable m1.aemeasurable
  have e2 := memLp_map_measure_iff (μ := μ) (p := 2) (g := F) hF.aestronglyMeasurable m2.aemeasurable
  refine e1.1 ?_
  have : P.map (fun ω => (KF003.path x ω, KF003.path Y ω)) = μ.map (fun ω => (KF003.path s ω, KF003.path (obs s N) ω)) := hl
  rw [this]
  exact e2.2 hm

theorem moments_of_law (hx : ∀ t, Measurable (x t)) (hY : ∀ I, Measurable (Y I)) (h : Model μ s N Ss S)
    (hl : jointLaw P x Y = jointLaw μ s (obs s N)) : Moments P x Y Ss S := by
  have hs := h.signal.dens
  have hn := h.noise.dens
  have mo : ∀ I, MemLp (obs s N I) 2 μ := fun I => (h.near_obs I).1
  refine ⟨hs, hs.admissible.add hn, fun t => ?_, fun I => ?_, fun t => ?_, fun I => ?_, fun t I => ?_, fun I J => ?_⟩
  · exact law_memLp hx hY h hl (F := fun z => z.1 t) (by fun_prop) (h.signal.memLp t)
  · exact law_memLp hx hY h hl (F := fun z => z.2 I) (by fun_prop) (mo I)
  · exact (law_integral hx hY h hl (F := fun z => z.1 t) (by fun_prop)).trans (h.signal.mean t)
  · exact (law_integral hx hY h hl (F := fun z => z.2 I) (by fun_prop)).trans ((h.near_obs I).integral_eq_zero h.gaussian h.mean)
  · refine (law_integral hx hY h hl (F := fun z => z.1 t * z.2 I) (by fun_prop)).trans ?_
    have := h.joint_cov (Sum.inl t) (Sum.inr I)
    simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, integral_zero, add_zero] at this
    exact this
  · refine (law_integral hx hY h hl (F := fun z => z.2 I * z.2 J) (by fun_prop)).trans ?_
    have := h.joint_cov (Sum.inr I) (Sum.inr J)
    simp only [Sum.elim_inr] at this
    refine this.trans (integral_spec_add hs.admissible hn ?_ ?_).symm
    · exact (memLp_spanCas hs.admissible I).integrable_mul (memLp_spanCas hs.admissible J)
    · exact (memLp_spanCas hn I).integrable_mul (memLp_spanCas hn J)

end Moments

section Symbols
variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ρ : Measure ℝ} {X : ι → Ω → ℝ} {x : ι → ℝ → ℝ}

/-- Every member of the closed span has a symbol. -/
theorem exists_sym (hX : ∀ i, MemLp (X i) 2 μ) (hx : ∀ i, MemLp (x i) 2 ρ)
    (hg : ∀ i j, ∫ ω, X i ω * X j ω ∂μ = ∫ ω, x i ω * x j ω ∂ρ) {Z : Ω → ℝ} (h : Near μ X Z) : ∃ p, Sym μ ρ X x Z p := by
  choose c hc using fun n : ℕ => h.2 ((1 : ℝ) / (n + 1)) (by positivity)
  have hs : ∀ n, Sym μ ρ X x (comb X (c n)) (comb x (c n)) := fun n => Sym.comb (Sym.self hX hx) (c n)
  set b : ℕ → Lp ℝ 2 μ := fun n => (hs n).1.toLp _
  set a : ℕ → Lp ℝ 2 ρ := fun n => (hs n).2.1.toLp _
  have hd : ∀ m n, dist (a m) (a n) = dist (b m) (b n) := fun m n => by
    have e := ((hs m).sub (hs n)).integral_mul hX hx hg ((hs m).sub (hs n))
    have n1 : dist (a m) (a n) ^ 2 = dist (b m) (b n) ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, ← MemLp.toLp_sub, ← MemLp.toLp_sub, norm_toLp_sq, norm_toLp_sq]
      simp only [Pi.sub_apply, pow_two]
      exact e.symm
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 n1
  have hb : Tendsto b atTop (𝓝 (h.1.toLp Z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h2 : ∀ n, dist (b n) (h.1.toLp Z) ≤ √(1 / ((n : ℝ) + 1)) := fun n => by
      refine Real.le_sqrt_of_sq_le ?_
      rw [dist_comm, dist_eq_norm, ← MemLp.toLp_sub, norm_toLp_sq]
      exact hc n
    refine squeeze_zero (fun n => dist_nonneg) h2 ?_
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : CauchySeq a := by
    have := hb.cauchySeq
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at this ⊢
    simpa only [hd] using this
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete ha
  have hpm := Lp.memLp p
  have ep : hpm.toLp p = p := Lp.toLp_coeFn p hpm
  refine ⟨p, h.1, hpm, fun A q hA hq h0 => ?_⟩
  have t1 : Tendsto (fun n => inner ℝ (hA.toLp A) (b n)) atTop (𝓝 (inner ℝ (hA.toLp A) (h.1.toLp Z))) := tendsto_const_nhds.inner hb
  have t2 : Tendsto (fun n => inner ℝ (hq.toLp q) (a n)) atTop (𝓝 (inner ℝ (hq.toLp q) p)) := tendsto_const_nhds.inner hp
  have e : ∀ n, inner ℝ (hA.toLp A) (b n) = inner ℝ (hq.toLp q) (a n) := fun n => by
    simp only [b, a]
    rw [inner_toLp, inner_toLp]
    exact (hs n).2.2 A q hA hq h0
  simp only [e] at t1
  have := tendsto_nhds_unique t1 t2
  rwa [inner_toLp, ← ep, inner_toLp] at this

end Symbols

section Cross
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {x : ℝ → Ω → ℝ} {Y : Span → Ω → ℝ} {Ss S : ℝ → ℝ}

theorem memLp_signal_of_sum (h0 : ∀ ω, 0 ≤ S ω) {p : ℝ → ℝ}
    (hp : MemLp p 2 (spec fun ω => Ss ω + S ω)) : MemLp p 2 (spec Ss) := by
  refine hp.mono_measure ?_
  refine withDensity_mono (Eventually.of_forall fun ω => ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right (by linarith [h0 ω]) (by positivity)

/-- The cross moment of the signal with a functional of the observation is the integral of the symbols against `S_s`. -/
theorem Moments.cross_sym (h : Moments P x Y Ss S) (h0 : ∀ ω, 0 ≤ S ω) {Z : Ω → ℝ} {p : ℝ → ℝ}
    (hZ : Sym P (spec fun ω => Ss ω + S ω) Y spanCas Z p) (t : ℝ) : ∫ ω, x t ω * Z ω ∂P = ∫ ω, cas t ω * p ω ∂spec Ss := by
  have hs := h.sig
  have ha := h.adm
  set a : ℝ → ℝ := fun ω => cas t ω * (Ss ω / (Ss ω + S ω))
  have hr : ∀ ω, 0 ≤ Ss ω / (Ss ω + S ω) ∧ Ss ω / (Ss ω + S ω) ≤ 1 := fun ω =>
    ⟨div_nonneg (hs.nonneg ω) (ha.nonneg ω), div_le_one_of_le₀ (by linarith [h0 ω]) (ha.nonneg ω)⟩
  have hc : Measurable (cas t) := by unfold cas; fun_prop
  have ham : Measurable a := hc.mul (hs.meas.div ha.meas)
  have hT : ∀ ω, (Ss ω + S ω) * (Ss ω / (Ss ω + S ω)) = Ss ω := fun ω => by
    rcases (ha.nonneg ω).eq_or_lt with e | e
    · have e' : Ss ω + S ω = 0 := e.symm
      have : Ss ω = 0 := by linarith [hs.nonneg ω, h0 ω]
      rw [e', this]; simp
    · exact mul_div_cancel₀ _ (show Ss ω + S ω ≠ 0 from e.ne')
  have hal : MemLp a 2 (spec fun ω => Ss ω + S ω) := by
    rw [memLp_spec ha.meas ha.nonneg ham.aestronglyMeasurable]
    refine (hs.integrable.const_mul (4 / (2 * Real.pi))).mono' ((ha.meas.div_const _).mul (ham.pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (ha.nonneg ω) (by positivity)) (sq_nonneg _))]
    have e1 : (Ss ω + S ω) / (2 * Real.pi) * a ω ^ 2 = cas t ω ^ 2 * (Ss ω / (Ss ω + S ω)) * Ss ω / (2 * Real.pi) := by
      have := hT ω
      calc _ = cas t ω ^ 2 * (Ss ω / (Ss ω + S ω)) * ((Ss ω + S ω) * (Ss ω / (Ss ω + S ω))) / (2 * Real.pi) := by simp only [a]; ring
        _ = _ := by rw [this]
    have e2 : cas t ω ^ 2 ≤ 4 := by have := sq_le_sq' (by linarith [neg_abs_le (cas t ω), cas_abs_le t ω]) ((le_abs_self _).trans (cas_abs_le t ω)); linarith
    rw [e1, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hs.nonneg ω)) (by positivity)
    nlinarith [sq_nonneg (cas t ω), (hr ω).1, (hr ω).2]
  have e : ∀ q : ℝ → ℝ, ∫ ω, a ω * q ω ∂spec (fun ω => Ss ω + S ω) = ∫ ω, cas t ω * q ω ∂spec Ss := fun q => by
    rw [integral_spec ha.meas ha.nonneg, integral_spec hs.meas hs.nonneg]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    calc _ = cas t ω * q ω * ((Ss ω + S ω) * (Ss ω / (Ss ω + S ω))) / (2 * Real.pi) := by simp only [a]; ring
      _ = _ := by rw [hT]; ring
  rw [← e]
  exact hZ.2.2 (x t) a (h.memx t) hal fun I => by rw [h.cross, e]

end Cross

/-- An even spectral measure is invariant under `ω ↦ -ω`. -/
theorem spec_neg {T : ℝ → ℝ} (hm : Measurable T) (he : ∀ ω, T (-ω) = T ω) : MeasurePreserving (fun ω : ℝ => -ω) (spec T) (spec T) := by
  refine ⟨measurable_neg, ?_⟩
  have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply measurable_neg hA, spec, withDensity_apply _ (measurable_neg hA), withDensity_apply _ hA]
  conv_rhs => rw [← h1]
  have hf : Measurable fun ω => ENNReal.ofReal (T ω / (2 * Real.pi)) := (hm.div_const _).ennreal_ofReal
  rw [setLIntegral_map hA hf measurable_neg]
  simp only [he]

theorem memLp_parts {T : ℝ → ℝ} (hm : Measurable T) (he : ∀ ω, T (-ω) = T ω) {H : ℝ → ℂ} (hH : Transfer H) {I : Span}
    (hp : MemLp (filtSym H I) 2 (spec T)) :
    MemLp (fun ω => (H ω * spanFT I ω).re) 2 (spec T) ∧ MemLp (fun ω => (H ω * spanFT I ω).im) 2 (spec T) := by
  have hn : MemLp (fun ω => filtSym H I (-ω)) 2 (spec T) := hp.comp_measurePreserving (spec_neg hm he)
  constructor
  · refine ((hp.add hn).const_mul (1 / 2)).ae_eq (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply]
    rw [filtSym_neg hH, filtSym]; ring
  · refine ((hp.sub hn).const_mul (1 / 2)).ae_eq (Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]
    rw [filtSym_neg hH, filtSym]; ring

section Main
variable {Ω Ω₁ Ω₂ : Type*} [mΩ : MeasurableSpace Ω] [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂] {P : Measure Ω} {μ₁ : Measure Ω₁}
  {μ₂ : Measure Ω₂} {s₁ : ℝ → Ω₁ → ℝ} {s₂ : ℝ → Ω₂ → ℝ} {N₁ : Span → Ω₁ → ℝ} {N₂ : Span → Ω₂ → ℝ} {Ss S₁ S₂ : ℝ → ℝ} {x : ℝ → Ω → ℝ}
  {Y₂ Z n : Span → Ω → ℝ}

theorem moments₂ (h₂ : Model μ₂ s₂ N₂ Ss S₂) {L₁ : Measure ((ℝ → ℝ) × (Span → ℝ))} (G : Realises P x Y₂ Z n L₁ (jointLaw μ₂ s₂ (obs s₂ N₂))) :
    Moments P x Y₂ Ss S₂ := moments_of_law G.meas_x G.meas_Y h₂ G.law₂

theorem moments₁ (h₁ : Model μ₁ s₁ N₁ Ss S₁) {L₂ : Measure ((ℝ → ℝ) × (Span → ℝ))} (G : Realises P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) L₂) :
    Moments P x (fun I ω => Z I ω + n I ω) Ss S₁ := moments_of_law G.meas_x (fun I => (G.meas_Z I).add (G.meas_n I)) h₁ G.law₁

theorem memLp_noise (h₁ : Model μ₁ s₁ N₁ Ss S₁) {L₂ : Measure ((ℝ → ℝ) × (Span → ℝ))}
    (G : LinGarbling P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) L₂) (I : Span) : MemLp (n I) 2 P := by
  have := ((moments₁ h₁ G.toRealises).memY I).sub (G.linear I).1
  refine this.ae_eq (Eventually.of_forall fun ω => ?_)
  simp

theorem mean_linear (h₂ : Model μ₂ s₂ N₂ Ss S₂) {L₁ : Measure ((ℝ → ℝ) × (Span → ℝ))}
    (G : LinGarbling P x Y₂ Z n L₁ (jointLaw μ₂ s₂ (obs s₂ N₂))) (I : Span) : ∫ ω, Z I ω ∂P = 0 := by
  have := G.prob
  have M := moments₂ h₂ G.toRealises
  have := (G.linear I).orth M.memY (A := fun _ => 1) (memLp_const 1) fun J => by simpa using M.meanY J
  simpa using this

/-- KI-X2. The cross moments of a garbling that realises `θ₁`: `𝔼[s(t) Y'(I)] = ∫ Re(∫_I e^{iuω}du · e^{-itω}) S_s dω/2π`. -/
theorem realised_cross_spectrum (h₁ : Model μ₁ s₁ N₁ Ss S₁) {L₂ : Measure ((ℝ → ℝ) × (Span → ℝ))}
    (G : Realises P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) L₂) (t : ℝ) (I : Span) :
    ∫ ω, x t ω * (Z I ω + n I ω) ∂P = ∫ ω, (spanFT I ω * Complex.exp (-(t * ω) * Complex.I)).re ∂spec Ss := by
  have hs := h₁.signal.dens
  have := isFiniteMeasure_spec hs
  rw [(moments₁ h₁ G).cross t I]
  simp only [spanCas_eq, cas]
  rw [integral_hartley hs.meas hs.nonneg hs.even (memLp_cos _ t) (memLp_spanCos hs.admissible I) (memLp_sin _ t) (memLp_spanSin hs.admissible I)
    (fun ω => by simp) (spanCos_neg I) (fun ω => by simp) (spanSin_neg I)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have e : Complex.exp (-(t * ω) * Complex.I) = ⟨Real.cos (t * ω), -Real.sin (t * ω)⟩ := by
    rw [show (-((t : ℂ) * ω)) * Complex.I = ((-(t * ω) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  simp only [e, spanFT, Complex.mul_re]
  ring

/-- The noise, being independent of the signal, contributes nothing to the cross moments. -/
theorem cross_noise (h₁ : Model μ₁ s₁ N₁ Ss S₁) {L₂ : Measure ((ℝ → ℝ) × (Span → ℝ))}
    (G : LinGarbling P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) L₂) (t : ℝ) (I : Span) : ∫ ω, x t ω * n I ω ∂P = 0 := by
  have hi : IndepFun (x t) (n I) P := (G.indep.comp (φ := fun f : Span → ℝ => f I) (ψ := fun z : (ℝ → ℝ) × (Span → ℝ) => z.1 t)
    (by fun_prop) (by fun_prop)).symm
  rw [hi.integral_fun_mul_eq_mul_integral (G.meas_x t).aestronglyMeasurable (G.meas_n I).aestronglyMeasurable, (moments₁ h₁ G.toRealises).meanx, zero_mul]

theorem cross_linear (h₁ : Model μ₁ s₁ N₁ Ss S₁) {L₂ : Measure ((ℝ → ℝ) × (Span → ℝ))}
    (G : LinGarbling P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) L₂) (t : ℝ) (I : Span) :
    ∫ ω, x t ω * Z I ω ∂P = ∫ ω, cas t ω * spanCas I ω ∂spec Ss := by
  have M := moments₁ h₁ G.toRealises
  have e := M.cross t I
  have i := integral_add ((M.memx t).integrable_mul (G.linear I).1) ((M.memx t).integrable_mul (memLp_noise h₁ G I))
  simp only [Pi.mul_apply] at i
  simp only [mul_add] at e
  rw [i, cross_noise h₁ G, add_zero] at e
  exact e

/-- KI-X1. The cross-spectrum of the signal with the filtered observation is `H S_s`:
`𝔼[s(t) Z(I)] = ∫ Re(H(ω) ∫_I e^{iuω}du · e^{-itω}) S_s dω/2π`. -/
theorem filter_cross_spectrum (h₂ : Model μ₂ s₂ N₂ Ss S₂) (hx : ∀ t, Measurable (x t)) (hY : ∀ I, Measurable (Y₂ I))
    (hl : jointLaw P x Y₂ = jointLaw μ₂ s₂ (obs s₂ N₂)) {H : ℝ → ℂ} (hH : IsFilter P Y₂ (fun ω => Ss ω + S₂ ω) H Z) (t : ℝ) (I : Span) :
    ∫ ω, x t ω * Z I ω ∂P = ∫ ω, (H ω * spanFT I ω * Complex.exp (-(t * ω) * Complex.I)).re ∂spec Ss := by
  have hs := h₂.signal.dens
  have := isFiniteMeasure_spec hs
  have M := moments_of_law hx hY h₂ hl
  rw [M.cross_sym h₂.noise.dens.nonneg (hH.2 I) t]
  have hp := memLp_signal_of_sum h₂.noise.dens.nonneg (hH.2 I).2.1
  obtain ⟨hre, him⟩ := memLp_parts hs.meas hs.even hH.1 hp
  have en : ∀ ω, H (-ω) * spanFT I (-ω) = (starRingEnd ℂ) (H ω * spanFT I ω) := fun ω => by rw [map_mul, hH.1.herm, spanFT_neg]
  simp only [cas, filtSym]
  rw [integral_hartley hs.meas hs.nonneg hs.even (memLp_cos _ t) hre (memLp_sin _ t) him (fun ω => by simp)
    (fun ω => by rw [en, Complex.conj_re]) (fun ω => by simp) (fun ω => by rw [en, Complex.conj_im])]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have e : Complex.exp (-(t * ω) * Complex.I) = ⟨Real.cos (t * ω), -Real.sin (t * ω)⟩ := by
    rw [show (-((t : ℂ) * ω)) * Complex.I = ((-(t * ω) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  simp only [e]
  rw [Complex.mul_re (H ω * spanFT I ω)]
  ring

/-- The symbol of a linear garbling is that of the interval wherever the signal has power. -/
theorem symbol_eq (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂)
    (G : LinGarbling P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂))) {I : Span} {p : ℝ → ℝ}
    (hp : Sym P (spec fun ω => Ss ω + S₂ ω) Y₂ spanCas (Z I) p) : ∀ᵐ ω, 0 < Ss ω → p ω = spanCas I ω := by
  have hs := h₂.signal.dens
  have M := moments₂ h₂ G.toRealises
  refine eq_on_signal hs (memLp_signal_of_sum h₂.noise.dens.nonneg hp.2.1) (memLp_spanCas hs.admissible I) fun t => ?_
  rw [← M.cross_sym h₂.noise.dens.nonneg hp t, cross_linear h₁ G]

/-- A filter output is linear in the observation: class T is contained in class L. -/
theorem IsFilter.lin (h₂ : Model μ₂ s₂ N₂ Ss S₂) {L₁ : Measure ((ℝ → ℝ) × (Span → ℝ))} (R : Realises P x Y₂ Z n L₁ (jointLaw μ₂ s₂ (obs s₂ N₂)))
    {H : ℝ → ℂ} (hH : IsFilter P Y₂ (fun ω => Ss ω + S₂ ω) H Z) : LinGarbling P x Y₂ Z n L₁ (jointLaw μ₂ s₂ (obs s₂ N₂)) :=
  ⟨R, fun I => (hH.2 I).near (moments₂ h₂ R).memY⟩

/-- KI-H1. Without any positivity assumption: `H = 1` almost everywhere where `S_s > 0`. -/
theorem transfer_eq_one_on (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂)
    (R : Realises P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂))) {H : ℝ → ℂ}
    (hH : IsFilter P Y₂ (fun ω => Ss ω + S₂ ω) H Z) : ∀ᵐ ω, 0 < Ss ω → H ω = 1 :=
  transfer_one_of_symbols h₂.signal.dens.even hH.1 fun I => symbol_eq h₁ h₂ (hH.lin h₂ R) (hH.2 I)

/-- KI-H2. For `S_s > 0` almost everywhere, `H = 1` almost everywhere. -/
theorem transfer_eq_one (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂) (hpos : ∀ᵐ ω, 0 < Ss ω)
    (R : Realises P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂))) {H : ℝ → ℂ}
    (hH : IsFilter P Y₂ (fun ω => Ss ω + S₂ ω) H Z) : ∀ᵐ ω, H ω = 1 := by
  filter_upwards [transfer_eq_one_on h₁ h₂ R hH, hpos] with ω a b using a b

/-- KI-I. The operator is the identity, for every linear `Z`, time-invariant or not. -/
theorem linear_part_eq (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂) (hpos : ∀ᵐ ω, 0 < Ss ω)
    (G : LinGarbling P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂))) (I : Span) : Z I =ᵐ[P] Y₂ I := by
  have M := moments₂ h₂ G.toRealises
  have hx := memLp_spanCas M.adm
  obtain ⟨p, hp⟩ := exists_sym M.memY hx M.gram (G.linear I)
  have hd := hp.sub (Sym.self M.memY hx I)
  have e := hd.integral_mul M.memY hx M.gram hd
  have h0 : ∫ ω, (p ω - spanCas I ω) * (p ω - spanCas I ω) ∂spec (fun ω => Ss ω + S₂ ω) = 0 := by
    refine integral_eq_zero_of_ae ((spec_ac _).ae_le ?_)
    filter_upwards [symbol_eq h₁ h₂ G hp, hpos] with ω a b
    simp [a b]
  rw [h0] at e
  have := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg _) (hd.1.integrable_mul hd.1)).1 e
  filter_upwards [this] with ω hω
  exact sub_eq_zero.1 (mul_self_eq_zero.1 hω)

end Main

end RLT.KF005
