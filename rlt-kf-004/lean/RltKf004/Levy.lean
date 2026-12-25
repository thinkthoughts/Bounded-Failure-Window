/-
RLT-KF-004, part 8: the printed alternative (i) ⇒ (ii) through `t → ∞` (KE-5).
-/
import RltKf004.Orderings

namespace RLT.KF004

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

/-- Errors along an increasing sequence of σ-fields converge to the error given their join. -/
theorem mse_tendsto {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [hμ : IsProbabilityMeasure μ] (F : Filtration ℕ m0) {Z : Ω → ℝ}
    (hZ : MemLp Z 2 μ) : Tendsto (fun n => KF003.mse μ (F n) Z) atTop (𝓝 (KF003.mse μ (⨆ n, F n) Z)) := by
  have hsup : ⨆ n, F n ≤ m0 := iSup_le F.le
  have hsplit : ∀ {m : MeasurableSpace Ω}, m ≤ m0 → KF003.mse μ m Z = ∫ ω, Z ω ^ 2 ∂μ - ∫ ω, (μ[Z|m]) ω ^ 2 ∂μ := fun hm => by
    have h := KF003.mse_pythagoras (W := fun _ => 0) hm hZ (memLp_const 0) stronglyMeasurable_const
    simp only [sub_zero] at h
    linarith
  have hc : ∀ {m : MeasurableSpace Ω}, MemLp (μ[Z|m]) 2 μ := hZ.condExp one_le_two
  have hanti : Antitone fun n => KF003.mse μ (F n) Z := fun i j hij => KF003.mse_antitone (F.mono hij) (F.le j) hZ
  have hbdd : BddBelow (range fun n => KF003.mse μ (F n) Z) :=
    ⟨KF003.mse μ (⨆ n, F n) Z, by rintro _ ⟨n, rfl⟩; exact KF003.mse_antitone (le_iSup (fun n => F n) n) hsup hZ⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ n, KF003.mse μ (F n) Z
  have h1 : KF003.mse μ (⨆ n, F n) Z ≤ L := le_ciInf fun n => KF003.mse_antitone (le_iSup (fun n => F n) n) hsup hZ
  -- Fatou for the squares of the conditional means, along Lévy's almost sure convergence
  have h2 : ∫ ω, (μ[Z|⨆ n, F n]) ω ^ 2 ∂μ ≤ ∫ ω, Z ω ^ 2 ∂μ - L := by
    have hn : ∀ n, ∫ ω, (μ[Z|F n]) ω ^ 2 ∂μ ≤ ∫ ω, Z ω ^ 2 ∂μ - L := fun n => by
      have := hsplit (F.le n)
      have := ciInf_le hbdd n
      linarith
    have h0 : 0 ≤ ∫ ω, Z ω ^ 2 ∂μ - L := (integral_nonneg fun ω => sq_nonneg _).trans (hn 0)
    rw [← ENNReal.ofReal_le_ofReal_iff h0, ofReal_integral_eq_lintegral_ofReal hc.integrable_sq (Eventually.of_forall fun ω => sq_nonneg _)]
    calc ∫⁻ ω, ENNReal.ofReal ((μ[Z|⨆ n, F n]) ω ^ 2) ∂μ
        = ∫⁻ ω, liminf (fun n => ENNReal.ofReal ((μ[Z|F n]) ω ^ 2)) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [tendsto_ae_condExp (ℱ := F) (μ := μ) Z] with ω hω
          exact (ENNReal.tendsto_ofReal (hω.pow 2)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal ((μ[Z|F n]) ω ^ 2) ∂μ) atTop :=
          lintegral_liminf_le' fun n => (hc.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
      _ ≤ ENNReal.ofReal (∫ ω, Z ω ^ 2 ∂μ - L) := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal hc.integrable_sq (Eventually.of_forall fun ω => sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hn n)
  have h3 : KF003.mse μ (⨆ n, F n) Z = L := le_antisymm h1 (by rw [hsplit hsup]; linarith)
  rw [h3]
  exact hlim

/-- The causal σ-fields at the times `0, 1, 2, …`. -/
noncomputable def pastFiltration {Ω : Type*} [m0 : MeasurableSpace Ω] {Y : Span → Ω → ℝ} (hY : ∀ I, Measurable (Y I)) : Filtration ℕ m0 where
  seq n := KF003.obsField Y (Iic ⟨n, n⟩)
  mono' i j hij := iSup₂_mono' fun I hI => ⟨I, le_trans (b := (⟨i, i⟩ : Span)) hI (by
    change max (i : ℝ) i ≤ max (j : ℝ) j
    simpa using hij), le_rfl⟩
  le' n := iSup₂_le fun I _ => (hY I).comap_le

theorem iSup_pastFiltration {Ω : Type*} [m0 : MeasurableSpace Ω] {Y : Span → Ω → ℝ} (hY : ∀ I, Measurable (Y I)) :
    ⨆ n, pastFiltration hY n = KF003.sig (KF003.path Y) := by
  rw [← KF003.obsField_univ]
  refine le_antisymm (iSup_le fun n => iSup₂_mono' fun I _ => ⟨I, mem_univ I, le_rfl⟩) (iSup₂_le fun I _ => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge I.last
  refine le_iSup_of_le n (le_iSup₂_of_le (f := fun I (_ : I ∈ Iic (⟨n, n⟩ : Span)) => KF003.sig (Y I)) I ?_ le_rfl)
  change I.last ≤ max (n : ℝ) n
  simpa using hn

/-- The error given the observations up to time `n` converges to the two-sided error. -/
theorem past_error_tendsto {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [hμ : IsProbabilityMeasure μ] {Y : Span → Ω → ℝ}
    (hY : ∀ I, Measurable (Y I)) {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) :
    Tendsto (fun n : ℕ => KF003.mse μ (KF003.obsField Y (Iic ⟨n, n⟩)) Z) atTop (𝓝 (KF003.mse μ (KF003.sig (KF003.path Y)) Z)) := by
  have := mse_tendsto (pastFiltration hY) hZ
  rwa [iSup_pastFiltration] at this

/-- KE-5. (i) ⇒ (ii) as in the last paragraph of the printed proof: the causal inequality at each `t`, then `t → ∞`. -/
theorem dominates_of_causal_levy {Ω₁ Ω₂ : Type} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {s₁ : ℝ → Ω₁ → ℝ} {s₂ : ℝ → Ω₂ → ℝ} {N₁ : Span → Ω₁ → ℝ} {N₂ : Span → Ω₂ → ℝ} {Ss S₁ S₂ : ℝ → ℝ} (h₁ : Model μ₁ s₁ N₁ Ss S₁)
    (h₂ : Model μ₂ s₂ N₂ Ss S₂) (hpos : ∀ᵐ ω, 0 < Ss ω)
    (h : CausalLE (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂))) : ∀ᵐ ω, S₂ ω ≤ S₁ ω := by
  obtain ⟨Ω, V, mΩ, mV, P, x, Y₂, Y', U, hP, hg, hl2, hl1⟩ := h
  have hμ₁ := h₁.signal.gauss.isProbabilityMeasure
  have hμ₂ := h₂.signal.gauss.isProbabilityMeasure
  refine dominates_of_two_sided h₁ h₂ hpos fun c => ?_
  have hZ := memLp_transfer hg.signal (Measurable.of_eval hg.obs) h₂ hl2 c
  refine le_of_tendsto_of_tendsto' (past_error_tendsto h₂.obs_measurable (memLp_comb h₂.signal.memLp c))
    (past_error_tendsto h₁.obs_measurable (memLp_comb h₁.signal.memLp c)) fun n => ?_
  have e1 := KF003.causal_transferred hg (Measurable.of_eval h₁.signal.meas) h₁.obs_measurable hl1 (measurable_pathComb c) hZ ⟨n, n⟩
  have e2 := field_mse_eq_of_law hg.signal hg.obs (Measurable.of_eval h₂.signal.meas) h₂.obs_measurable hl2 (measurable_pathComb c) hZ (Iic ⟨n, n⟩)
  exact e2.symm.le.trans e1

end RLT.KF004
