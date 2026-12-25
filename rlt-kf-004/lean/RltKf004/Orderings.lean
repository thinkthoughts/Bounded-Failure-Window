/-
RLT-KF-004, part 7: the four orderings, their implications, and Theorem 7.6 (KE-1 to KE-5, KE-T, KE-C1, KE-B3).
-/
import RltKf004.Signal

namespace RLT.KF004

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

/-- KE-2. (iii) ⇒ (i). -/
theorem AdditiveLE.causal {L₁ L₂ : Measure ((ℝ → ℝ) × (Span → ℝ))} (h : AdditiveLE L₁ L₂) : CausalLE L₁ L₂ := by
  obtain ⟨D, Ω, mΩ, P, x, Y₂, ξ, hP, hx, hY, hξ, hi, h2, h1⟩ := h
  refine ⟨Ω, Span → ℝ, mΩ, inferInstance, P, x, Y₂, fun I ω => Y₂ I ω + ξ I ω, KF003.path ξ, hP, ?_, h2, h1⟩
  refine ⟨Measurable.of_eval hx, hY, Measurable.of_eval hξ.meas, fun I => (hY I).add (hξ.meas I), hi, fun t => ?_⟩
  refine iSup₂_le fun I hI => ?_
  have m1 : Measurable[KF003.obsField Y₂ (Iic t) ⊔ KF003.sig (KF003.path ξ)] (Y₂ I) :=
    (comap_measurable (Y₂ I)).mono (le_sup_of_le_left (le_iSup₂_of_le I hI le_rfl)) le_rfl
  have m2 : Measurable[KF003.obsField Y₂ (Iic t) ⊔ KF003.sig (KF003.path ξ)] (ξ I) :=
    ((measurable_pi_apply I).comp (comap_measurable (KF003.path ξ))).mono le_sup_right le_rfl
  exact (m1.add m2).comap_le

/-- KE-3. (i) ⇒ (iv), the accepted 003 statement. -/
theorem CausalLE.path {L₁ L₂ : Measure ((ℝ → ℝ) × (Span → ℝ))} (h : CausalLE L₁ L₂) : PathLE L₁ L₂ := by
  obtain ⟨Ω, V, mΩ, mV, P, x, Y₂, Y', U, hP, hg, h2, h1⟩ := h
  exact ⟨Ω, V, mΩ, mV, P, x, Y₂, Y', U, hP, hg.toGarbling, h2, h1⟩

/-- Equal joint process laws give equal errors for every sub-family of observations. -/
theorem field_mse_eq_of_law {Ω Ω' T : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [hμ : IsProbabilityMeasure μ] [hμ' : IsProbabilityMeasure μ'] {x : ℝ → Ω → ℝ} {x' : ℝ → Ω' → ℝ} {Y : T → Ω → ℝ} {Y' : T → Ω' → ℝ}
    (hx : Measurable (KF003.path x)) (hY : ∀ I, Measurable (Y I)) (hx' : Measurable (KF003.path x')) (hY' : ∀ I, Measurable (Y' I))
    (hl : μ.map (fun ω => (KF003.path x ω, KF003.path Y ω)) = μ'.map (fun ω => (KF003.path x' ω, KF003.path Y' ω))) {f : (ℝ → ℝ) → ℝ}
    (hf : Measurable f) (hZ : MemLp (f ∘ KF003.path x) 2 μ) (A : Set T) :
    KF003.mse μ (KF003.obsField Y A) (f ∘ KF003.path x) = KF003.mse μ' (KF003.obsField Y' A) (f ∘ KF003.path x') := by
  rw [← KF003.sig_restrict, ← KF003.sig_restrict]
  have hr : Measurable fun z : (ℝ → ℝ) × (T → ℝ) => (z.1, A.domRestrict z.2) := measurable_fst.prodMk (Measurable.of_eval fun u => (measurable_pi_apply u.1).comp measurable_snd)
  refine KF003.mse_eq_of_law hx (Measurable.of_eval fun u => hY u) hx' (Measurable.of_eval fun u => hY' u) ?_ hf hZ
  have := congrArg (Measure.map fun z : (ℝ → ℝ) × (T → ℝ) => (z.1, A.domRestrict z.2)) hl
  have e1 := Measure.map_map (μ := μ) hr (hx.prodMk (KF003.measurable_path hY))
  have e2 := Measure.map_map (μ := μ') hr (hx'.prodMk (KF003.measurable_path hY'))
  exact e1.symm.trans (this.trans e2)

section Main
variable {Ω₁ Ω₂ : Type} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {s₁ : ℝ → Ω₁ → ℝ}
  {s₂ : ℝ → Ω₂ → ℝ} {N₁ : Span → Ω₁ → ℝ} {N₂ : Span → Ω₂ → ℝ} {Ss S₁ S₂ : ℝ → ℝ}

/-- KE-1. (ii) ⇒ (iii), Proposition 7.5(1): the added noise has density `S₁ - S₂`. -/
theorem additive_of_dominates (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂) (h : ∀ᵐ ω, S₂ ω ≤ S₁ ω) :
    AddNoise (fun ω => max (S₁ ω - S₂ ω) 0) (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂)) := by
  have d₁ := h₁.noise.dens
  have d₂ := h₂.noise.dens
  set D : ℝ → ℝ := fun ω => max (S₁ ω - S₂ ω) 0
  have hDm : Measurable D := (d₁.meas.sub d₂.meas).max measurable_const
  have hD : Admissible D := by
    refine ⟨hDm, fun ω => le_max_right _ _, fun ω => by simp only [D, d₁.even, d₂.even], ?_⟩
    refine d₁.integrable.mono' (hDm.div (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (le_max_right _ _) (by positivity))]
    refine div_le_div_of_nonneg_right (max_le ?_ (d₁.nonneg ω)) (by positivity)
    linarith [d₂.nonneg ω]
  have he : (fun ω => S₂ ω + D ω) =ᵐ[volume] S₁ := h.mono fun ω hω => by
    simp only [D, max_eq_left (sub_nonneg.2 hω)]
    ring
  obtain ⟨Ω', m', ν, ξ, hν, hξ⟩ := exists_noise hD
  have hμ₂ := h₂.signal.gauss.isProbabilityMeasure
  have hsum := h₂.add_noise hξ
  have hsum' : Model (μ₂.prod ν) (fun t z => s₂ t z.1) (fun I z => N₂ I z.1 + ξ I z.2) Ss S₁ := ⟨hsum.signal, hsum.noise.congr d₁ he, hsum.indep⟩
  have hp : MeasurePreserving (Prod.fst : Ω₂ × Ω' → Ω₂) (μ₂.prod ν) μ₂ := measurePreserving_fst
  have hYm := h₂.obs_measurable
  have hpair : Measurable fun ω => (KF003.path s₂ ω, KF003.path (obs s₂ N₂) ω) :=
    (Measurable.of_eval h₂.signal.meas).prodMk (Measurable.of_eval hYm)
  refine ⟨Ω₂ × Ω', inferInstance, μ₂.prod ν, fun t z => s₂ t z.1, fun I z => obs s₂ N₂ I z.1, fun I z => ξ I z.2, inferInstance,
    fun t => (h₂.signal.meas t).comp measurable_fst, fun I => (hYm I).comp measurable_fst, ?_, ?_, ?_, ?_⟩
  · exact hξ.comp measurePreserving_snd
  · exact (indepFun_prod (X := fun ω => (KF003.path s₂ ω, KF003.path (obs s₂ N₂) ω)) (Y := fun ω I => ξ I ω) hpair
      (Measurable.of_eval hξ.meas)).symm
  · unfold jointLaw
    conv_rhs => rw [← hp.map_eq, Measure.map_map hpair measurable_fst]
    rfl
  · rw [← hsum'.jointLaw_eq h₁]
    congr 1
    funext I z
    simp only [obs]
    ring

/-- From the two-sided inequality for all finite combinations of signal values to the spectral inequality. -/
theorem dominates_of_two_sided (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂) (hpos : ∀ᵐ ω, 0 < Ss ω)
    (h : ∀ c : ℝ →₀ ℝ, KF003.mse μ₂ (KF003.sig (KF003.path (obs s₂ N₂))) (comb s₂ c)
      ≤ KF003.mse μ₁ (KF003.sig (KF003.path (obs s₁ N₁))) (comb s₁ c)) : ∀ᵐ ω, S₂ ω ≤ S₁ ω := by
  have := ae_le_of_trig h₁.signal.dens h₁.noise.dens.meas h₂.noise.dens.meas h₁.noise.dens.nonneg h₂.noise.dens.nonneg fun c => by
    have := h c
    rwa [h₁.mse_eq (Sym.comb h₁.signal.sym_self c), h₂.mse_eq (Sym.comb h₂.signal.sym_self c)] at this
  filter_upwards [this, hpos] with ω h3 h4 using h3 h4

theorem measurable_pathComb (c : ℝ →₀ ℝ) : Measurable (pathComb c) := by unfold pathComb; fun_prop

theorem memLp_transfer {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {x : ℝ → Ω → ℝ} {Y : Span → Ω → ℝ} (hx : Measurable (KF003.path x))
    (hY : Measurable (KF003.path Y)) (h₂ : Model μ₂ s₂ N₂ Ss S₂) (hl : jointLaw P x Y = jointLaw μ₂ s₂ (obs s₂ N₂)) (c : ℝ →₀ ℝ) :
    MemLp (pathComb c ∘ KF003.path x) 2 P := by
  have hq : Measurable fun z : (ℝ → ℝ) × (Span → ℝ) => pathComb c z.1 := (measurable_pathComb c).comp measurable_fst
  have e1 := memLp_map_measure_iff (μ := P) (p := 2) (f := fun ω => (KF003.path x ω, KF003.path Y ω)) hq.aestronglyMeasurable (hx.prodMk hY).aemeasurable
  have e2 := memLp_map_measure_iff (μ := μ₂) (p := 2) (f := fun ω => (KF003.path s₂ ω, KF003.path (obs s₂ N₂) ω)) hq.aestronglyMeasurable
    ((Measurable.of_eval h₂.signal.meas).prodMk (Measurable.of_eval h₂.obs_measurable)).aemeasurable
  unfold jointLaw at hl
  rw [hl, e2] at e1
  exact e1.1 (memLp_comb h₂.signal.memLp c)

/-- KE-4. (iv) ⇒ (ii). -/
theorem dominates_of_path (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂) (hpos : ∀ᵐ ω, 0 < Ss ω)
    (h : PathLE (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂))) : ∀ᵐ ω, S₂ ω ≤ S₁ ω := by
  obtain ⟨Ω, V, mΩ, mV, P, x, Y₂, Y', U, hP, hg, hl2, hl1⟩ := h
  have hμ₁ := h₁.signal.gauss.isProbabilityMeasure
  have hμ₂ := h₂.signal.gauss.isProbabilityMeasure
  refine dominates_of_two_sided h₁ h₂ hpos fun c => ?_
  have hZ := memLp_transfer hg.signal hg.obs h₂ hl2 c
  have e1 := KF003.lemma76a_transferred hg (Measurable.of_eval h₁.signal.meas) (Measurable.of_eval h₁.obs_measurable) hl1 (measurable_pathComb c) hZ
  have e2 := KF003.mse_eq_of_law hg.signal hg.obs (Measurable.of_eval h₂.signal.meas) (Measurable.of_eval h₂.obs_measurable) hl2
    (measurable_pathComb c) hZ
  rw [e2] at e1
  exact e1

/-- KE-T. **Theorem 7.6.** For a signal density positive almost everywhere and additive stationary Gaussian noises, the causal
ordering, the spectral ordering, the ordering by added independent Gaussian noise and the whole-path ordering coincide. -/
theorem theorem_7_6 (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂) (hpos : ∀ᵐ ω, 0 < Ss ω) :
    [CausalLE (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂)),
      ∀ᵐ ω, S₂ ω ≤ S₁ ω,
      AdditiveLE (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂)),
      PathLE (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂))].TFAE := by
  tfae_have 2 → 3 := fun h => ⟨_, additive_of_dominates h₁ h₂ h⟩
  tfae_have 3 → 1 := AdditiveLE.causal
  tfae_have 1 → 4 := CausalLE.path
  tfae_have 4 → 2 := dominates_of_path h₁ h₂ hpos
  tfae_finish

/-- KE-C1. Spectral dominance orders the filtering errors at every time: `P(θ₂) ≤ P(θ₁)`. -/
theorem filtering_error_le (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂) (h : ∀ᵐ ω, S₂ ω ≤ S₁ ω) (t : ℝ) :
    KF003.mse μ₂ (KF003.obsField (obs s₂ N₂) (Iic ⟨t, t⟩)) (s₂ t) ≤ KF003.mse μ₁ (KF003.obsField (obs s₁ N₁) (Iic ⟨t, t⟩)) (s₁ t) := by
  obtain ⟨Ω, V, mΩ, mV, P, x, Y₂, Y', U, hP, hg, hl2, hl1⟩ := AdditiveLE.causal ⟨_, additive_of_dominates h₁ h₂ h⟩
  have hμ₁ := h₁.signal.gauss.isProbabilityMeasure
  have hμ₂ := h₂.signal.gauss.isProbabilityMeasure
  have hZ := memLp_transfer hg.signal (Measurable.of_eval hg.obs) h₂ hl2 (Finsupp.single t 1)
  have hf : pathComb (Finsupp.single t 1) = fun f => f t := by
    funext f
    exact (Finsupp.sum_single_index (h := fun i r => r * f i) (a := t) (b := (1 : ℝ)) (by simp)).trans (one_mul _)
  rw [hf] at hZ
  have hft : Measurable fun f : ℝ → ℝ => f t := measurable_pi_apply t
  have e1 := KF003.causal_transferred hg (Measurable.of_eval h₁.signal.meas) h₁.obs_measurable hl1 hft hZ ⟨t, t⟩
  have e2 : KF003.mse P (KF003.obsField Y₂ (Iic ⟨t, t⟩)) ((fun f : ℝ → ℝ => f t) ∘ KF003.path x)
      = KF003.mse μ₂ (KF003.obsField (obs s₂ N₂) (Iic ⟨t, t⟩)) ((fun f : ℝ → ℝ => f t) ∘ KF003.path s₂) :=
    field_mse_eq_of_law hg.signal hg.obs (Measurable.of_eval h₂.signal.meas) h₂.obs_measurable hl2 hft hZ (Iic ⟨t, t⟩)
  exact e2.symm.le.trans e1

/-- KE-B3. White noises of densities `1/Π₁`, `1/Π₂` (the precision sweep): the causal ordering holds iff `Π₁ ≤ Π₂`. -/
theorem precision_ordered {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (h₁ : Model μ₁ s₁ N₁ Ss fun _ω => 1 / p₁)
    (h₂ : Model μ₂ s₂ N₂ Ss fun _ω => 1 / p₂) (hpos : ∀ᵐ ω, 0 < Ss ω) :
    CausalLE (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂)) ↔ p₁ ≤ p₂ := by
  have h : CausalLE (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂)) ↔ ∀ᵐ _ω : ℝ, 1 / p₂ ≤ 1 / p₁ := (theorem_7_6 h₁ h₂ hpos).out 1 2
  rw [h, one_div_le_one_div hp₂ hp₁]
  exact eventually_const

end Main

end RLT.KF004
