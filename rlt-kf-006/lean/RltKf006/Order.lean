/-
RLT-KF-006, part 3: from the causal order to the error curve. Theorem 7.2 for every lower set of observation times, Corollary 7.3 and
its reverse, the precision sweep of 004 as an instance.
-/
import RltKf006.Shape
import RltKf004.Orderings

namespace RLT.KF006

open MeasureTheory ProbabilityTheory Set Filter Topology

section Basic
variable {S J O O₁ O₂ : Type} [iS : MeasurableSpace S] [iO : MeasurableSpace O] [i₁ : MeasurableSpace O₁] [i₂ : MeasurableSpace O₂]
  {A : Set J} {z : S → ℝ}

theorem measurable_restrict_path {Ω : Type*} [mΩ : MeasurableSpace Ω] {Y : J → Ω → O} (hY : ∀ u, Measurable (Y u)) (A : Set J) :
    Measurable fun ω => A.domRestrict (KF003.path Y ω) :=
  (Set.measurable_restrict _).comp (KF003.measurable_path hY)

/-- KJ-O2. The error of the law is the error of every process with that law. -/
theorem err_of_process {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [hμ : IsProbabilityMeasure μ] {s : Ω → S} {Y : J → Ω → O}
    (hs : Measurable s) (hY : ∀ u, Measurable (Y u)) (hz : Measurable z) (hZ : MemLp (z ∘ s) 2 μ) (A : Set J) :
    err (μ.map fun ω => (s ω, KF003.path Y ω)) A z = KF003.mse μ (KF003.obsField Y A) (z ∘ s) := by
  have hm : Measurable fun ω => (s ω, KF003.path Y ω) := hs.prodMk (KF003.measurable_path hY)
  have hp : IsProbabilityMeasure (μ.map fun ω => (s ω, KF003.path Y ω)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hμ
  have hr : Measurable fun p : S × (J → O) => (p.1, A.domRestrict p.2) := measurable_fst.prodMk ((Set.measurable_restrict _).comp measurable_snd)
  have hc : ∀ u, Measurable fun p : S × (J → O) => p.2 u := fun u => (measurable_pi_apply u).comp measurable_snd
  have h := KF003.mse_eq_of_law (μ := μ) (μ₁ := μ.map fun ω => (s ω, KF003.path Y ω)) (s₁ := Prod.fst)
    (Y₁ := fun p => A.domRestrict (KF003.path (fun u (p : S × (J → O)) => p.2 u) p)) hs (measurable_restrict_path hY A) measurable_fst
    (measurable_restrict_path hc A) (by
      change μ.map _ = Measure.map (fun p : S × (J → O) => (p.1, A.domRestrict p.2)) _
      rw [Measure.map_map hr hm]; rfl) hz hZ
  rw [KF003.sig_restrict, KF003.sig_restrict] at h
  exact h.symm

theorem memLp_law {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {s : Ω → S} {Y : J → Ω → O} (hs : Measurable s)
    (hY : ∀ u, Measurable (Y u)) (hz : Measurable z) : MemLp (fun p : S × (J → O) => z p.1) 2 (μ.map fun ω => (s ω, KF003.path Y ω)) ↔ MemLp (z ∘ s) 2 μ :=
  memLp_map_measure_iff (hz.comp measurable_fst).aestronglyMeasurable (hs.prodMk (KF003.measurable_path hY)).aemeasurable

/-- KJ-O1. Theorem 7.2 for the observations in any lower set of times: `(≤ t)`, `(< t)`, or the whole axis. -/
theorem err_le_of_causalLE [iJ : Preorder J] {L₁ : Measure (S × (J → O₁))} {L₂ : Measure (S × (J → O₂))} (h : CausalLE L₁ L₂) (hA : IsLowerSet A)
    (hz : Measurable z) (hZ : MemLp (fun p : S × (J → O₂) => z p.1) 2 L₂) : err L₂ A z ≤ err L₁ A z := by
  obtain ⟨Ω, V, mΩ, mV, P, s, Y₂, Y', U, hP, hg, rfl, rfl⟩ := h
  have hZ' : MemLp (z ∘ s) 2 P := (memLp_law hg.signal hg.obs hz).1 hZ
  rw [err_of_process hg.signal hg.obs hz hZ', err_of_process hg.signal hg.garbled hz hZ']
  -- the garbling restricted to `A`
  have hr : KF003.Garbling P s (fun ω => A.domRestrict (KF003.path Y₂ ω)) U (fun ω => A.domRestrict (KF003.path Y' ω)) :=
    { signal := hg.signal
      obs := measurable_restrict_path hg.obs A
      noise := hg.noise
      garbled := measurable_restrict_path hg.garbled A
      indep := hg.indep.comp measurable_id (measurable_fst.prodMk ((Set.measurable_restrict _).comp measurable_snd))
      le_sup := by
        rw [KF003.sig_restrict, KF003.sig_restrict]
        refine iSup₂_le fun u hu => ?_
        calc KF003.sig (Y' u) ≤ KF003.obsField Y' (Iic u) := le_iSup₂_of_le u self_mem_Iic le_rfl
          _ ≤ KF003.obsField Y₂ (Iic u) ⊔ KF003.sig U := hg.le_sup u
          _ ≤ KF003.obsField Y₂ A ⊔ KF003.sig U := sup_le_sup_right (biSup_mono fun v hv => hA hv hu) _ }
  have := KF003.lemma76a_core hr (hz.comp (comap_measurable s)) hZ'
  rwa [KF003.sig_restrict, KF003.sig_restrict] at this

/-- The error is nonnegative and at most the second moment of the target. -/
theorem err_bounds {L : Measure (S × (J → O))} [hL : IsProbabilityMeasure L] (hZ : MemLp (fun p : S × (J → O) => z p.1) 2 L) (A : Set J) :
    0 ≤ err L A z ∧ err L A z ≤ ∫ p, z p.1 ^ 2 ∂L := by
  refine ⟨integral_nonneg fun ω => sq_nonneg _, ?_⟩
  have hm : KF003.obsField (fun u (p : S × (J → O)) => p.2 u) A ≤ Prod.instMeasurableSpace :=
    iSup₂_le fun u _ => ((measurable_pi_apply u).comp measurable_snd).comap_le
  have h := KF003.mse_le_of_measurable hm hZ (W := fun _ => 0) MemLp.zero' stronglyMeasurable_const
  unfold err
  simpa only [sub_zero] using h

end Basic

section Sweep
variable {S J : Type} [iS : MeasurableSpace S] [iJ : Preorder J] {A : Set J} {z : S → ℝ}

/-- The error along an ordered family, on any ordered set of parameters. -/
theorem sweep_antitone {ι : Type*} [hι : LinearOrder ι] {O : ι → Type} [iO : ∀ θ, MeasurableSpace (O θ)] {D : Set ι}
    {L : ∀ θ, Measure (S × (J → O θ))} (h : ∀ θ₁ ∈ D, ∀ θ₂ ∈ D, θ₁ < θ₂ → CausalLE (L θ₁) (L θ₂)) (hA : IsLowerSet A) (hz : Measurable z)
    (hZ : ∀ θ ∈ D, MemLp (fun p : S × (J → O θ) => z p.1) 2 (L θ)) : AntitoneOn (fun θ => err (L θ) A z) D := fun θ₁ h₁ θ₂ h₂ hle => by
  rcases hle.lt_or_eq with hlt | rfl
  · exact err_le_of_causalLE (h θ₁ h₁ θ₂ h₂ hlt) hA hz (hZ θ₂ h₂)
  · exact le_rfl

variable {O : ℝ → Type} [iO : ∀ θ, MeasurableSpace (O θ)] {D : Set ℝ} {L : ∀ θ, Measure (S × (J → O θ))}

/-- KJ-O3. **Corollary 7.3.** If `θ₁ < θ₂` implies `θ₁ ⪯c θ₂` on the domain, then the error is non-increasing, every failure set is an
initial segment, its class is Empty, All or a lower ray, and windows are impossible. If the error is continuous and the domain an interval,
the failure set is empty, the domain, or the part of the domain below a point `x` at which the error equals the tolerance.
H2′ is not assumed. -/
theorem corollary_7_3 (h : ∀ θ₁ ∈ D, ∀ θ₂ ∈ D, θ₁ < θ₂ → CausalLE (L θ₁) (L θ₂)) (hA : IsLowerSet A) (hz : Measurable z)
    (hZ : ∀ θ ∈ D, MemLp (fun p : S × (J → O θ) => z p.1) 2 (L θ)) :
    AntitoneOn (fun θ => err (L θ) A z) D ∧
      (∀ R, ∀ θ ∈ failureSet D (fun θ => err (L θ) A z) R, ∀ η ∈ D, η ≤ θ → η ∈ failureSet D (fun θ => err (L θ) A z) R) ∧
      (∀ R, LowerClass D (failureSet D (fun θ => err (L θ) A z) R)) ∧
      (D.OrdConnected → ContinuousOn (fun θ => err (L θ) A z) D → ∀ R, failureSet D (fun θ => err (L θ) A z) R = ∅ ∨
        failureSet D (fun θ => err (L θ) A z) R = D ∨ ∃ x ∈ D, failureSet D (fun θ => err (L θ) A z) R = D ∩ Iio x ∧ err (L x) A z = R) := by
  have hP := sweep_antitone h hA hz hZ
  refine ⟨hP, fun R θ hθ η hη hle => initial_segment hP R hθ hη hle, class_of_antitone hP, fun hD hc R => ?_⟩
  rcases trichotomy_lower hD hP hc R with h1 | h1 | ⟨x, hx, h1, h2, -⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr ⟨x, hx, h1, h2⟩)

/-- KJ-O4. Corollary 7.3 for the reverse ordering. -/
theorem corollary_7_3_reverse (h : ∀ θ₁ ∈ D, ∀ θ₂ ∈ D, θ₁ < θ₂ → CausalLE (L θ₂) (L θ₁)) (hA : IsLowerSet A) (hz : Measurable z)
    (hZ : ∀ θ ∈ D, MemLp (fun p : S × (J → O θ) => z p.1) 2 (L θ)) :
    MonotoneOn (fun θ => err (L θ) A z) D ∧
      (∀ R, ∀ θ ∈ failureSet D (fun θ => err (L θ) A z) R, ∀ η ∈ D, θ ≤ η → η ∈ failureSet D (fun θ => err (L θ) A z) R) ∧
      (∀ R, UpperClass D (failureSet D (fun θ => err (L θ) A z) R)) ∧
      (D.OrdConnected → ContinuousOn (fun θ => err (L θ) A z) D → ∀ R, failureSet D (fun θ => err (L θ) A z) R = ∅ ∨
        failureSet D (fun θ => err (L θ) A z) R = D ∨ ∃ x ∈ D, failureSet D (fun θ => err (L θ) A z) R = D ∩ Ioi x ∧ err (L x) A z = R) := by
  have hP : MonotoneOn (fun θ => err (L θ) A z) D := fun θ₁ h₁ θ₂ h₂ hle => by
    rcases hle.lt_or_eq with hlt | rfl
    · exact err_le_of_causalLE (h θ₁ h₁ θ₂ h₂ hlt) hA hz (hZ θ₁ h₁)
    · exact le_rfl
  refine ⟨hP, fun R θ hθ η hη hle => ⟨hη, hθ.2.trans_le (hP hθ.1 hη hle)⟩, class_of_monotone hP, fun hD hc R => ?_⟩
  rcases trichotomy_upper hD hP hc R with h1 | h1 | ⟨x, hx, h1, h2, -⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr ⟨x, hx, h1, h2⟩)

end Sweep

section Precision

/-- The order of 004 is the order of Definition 7.1 used here, for signals and integrated observations on the real line. -/
theorem causalLE_of_kf004 {L₁ L₂ : Measure ((ℝ → ℝ) × (KF004.Span → ℝ))} (h : KF004.CausalLE L₁ L₂) : CausalLE L₁ L₂ := by
  obtain ⟨Ω, V, mΩ, mV, P, x, Y₂, Y', U, hP, hg, h2, h1⟩ := h
  exact ⟨Ω, V, mΩ, mV, P, KF003.path x, Y₂, Y', U, hP, hg, h2, h1⟩

/-- KJ-O5. The precision sweep of Proposition 7.7(a): white noise of intensity `1/Π` over any signal of the 004 model. The signal density
is not assumed positive. -/
theorem precision_sweep {Ω : ℝ → Type} [mΩ : ∀ p, MeasurableSpace (Ω p)] {μ : ∀ p, Measure (Ω p)} {s : ∀ p, ℝ → Ω p → ℝ}
    {N : ∀ p, KF004.Span → Ω p → ℝ} {Ss : ℝ → ℝ} (h : ∀ p ∈ Ioi (0 : ℝ), KF004.Model (μ p) (s p) (N p) Ss fun _ω => 1 / p) (t R : ℝ) :
    (∀ p₁ ∈ Ioi (0 : ℝ), ∀ p₂ ∈ Ioi (0 : ℝ), p₁ < p₂ →
      CausalLE (KF004.jointLaw (μ p₁) (s p₁) (KF004.obs (s p₁) (N p₁))) (KF004.jointLaw (μ p₂) (s p₂) (KF004.obs (s p₂) (N p₂)))) ∧
    LowerClass (Ioi 0) (failureSet (Ioi 0)
      (fun p => KF003.mse (μ p) (KF003.obsField (KF004.obs (s p) (N p)) (Iic ⟨t, t⟩)) (s p t)) R) := by
  have ho : ∀ p₁ ∈ Ioi (0 : ℝ), ∀ p₂ ∈ Ioi (0 : ℝ), p₁ < p₂ →
      CausalLE (KF004.jointLaw (μ p₁) (s p₁) (KF004.obs (s p₁) (N p₁))) (KF004.jointLaw (μ p₂) (s p₂) (KF004.obs (s p₂) (N p₂))) :=
    fun p₁ h₁ p₂ h₂ hlt => causalLE_of_kf004 (KF004.AdditiveLE.causal ⟨_, KF004.additive_of_dominates (h p₁ h₁) (h p₂ h₂)
      (Eventually.of_forall fun _ => one_div_le_one_div_of_le h₁ hlt.le)⟩)
  refine ⟨ho, class_of_antitone (fun p₁ h₁ p₂ h₂ hle => ?_) R⟩
  exact KF004.filtering_error_le (h p₁ h₁) (h p₂ h₂) (Eventually.of_forall fun _ => one_div_le_one_div_of_le h₁ hle) t

end Precision

end RLT.KF006
