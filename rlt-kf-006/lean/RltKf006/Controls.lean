/-
RLT-KF-006, part 6: the registered negative controls NC-J01 to NC-J11, as formal counterexamples, and the positive control PC-J.
-/
import RltKf006.Ends
import RltKf006.Realise

namespace RLT.KF006

open MeasureTheory ProbabilityTheory Set Filter Topology

/-! ### Altered orders, for the controls only -/

section Altered
variable {S J O₁ O₂ : Type} [iS : MeasurableSpace S] [iJ : Preorder J] [i₁ : MeasurableSpace O₁] [i₂ : MeasurableSpace O₂]

/-- Definition 7.1 with causality dropped: a garbling of whole paths. -/
def WholePathLE (L₁ : Measure (S × (J → O₁))) (L₂ : Measure (S × (J → O₂))) : Prop :=
  ∃ (Ω V : Type) (_mΩ : MeasurableSpace Ω) (_mV : MeasurableSpace V) (P : Measure Ω) (s : Ω → S) (Y₂ : J → Ω → O₂) (Y' : J → Ω → O₁) (U : Ω → V),
    IsProbabilityMeasure P ∧ KF003.Garbling P s (KF003.path Y₂) U (KF003.path Y') ∧ P.map (fun ω => (s ω, KF003.path Y₂ ω)) = L₂ ∧
      P.map (fun ω => (s ω, KF003.path Y' ω)) = L₁

/-- Definition 7.1 with `U` independent of the signal alone. -/
def SignalIndepLE (L₁ : Measure (S × (J → O₁))) (L₂ : Measure (S × (J → O₂))) : Prop :=
  ∃ (Ω V : Type) (_mΩ : MeasurableSpace Ω) (_mV : MeasurableSpace V) (P : Measure Ω) (s : Ω → S) (Y₂ : J → Ω → O₂) (Y' : J → Ω → O₁) (U : Ω → V),
    IsProbabilityMeasure P ∧ Measurable s ∧ (∀ u, Measurable (Y₂ u)) ∧ (∀ u, Measurable (Y' u)) ∧ Measurable U ∧ IndepFun U s P ∧
      (∀ t, KF003.obsField Y' (Iic t) ≤ KF003.obsField Y₂ (Iic t) ⊔ KF003.sig U) ∧ P.map (fun ω => (s ω, KF003.path Y₂ ω)) = L₂ ∧
      P.map (fun ω => (s ω, KF003.path Y' ω)) = L₁

/-- Definition 7.1 with the laws of the signal and of `Y'` taken one by one. -/
def SeparateLawsLE (L₁ : Measure (S × (J → O₁))) (L₂ : Measure (S × (J → O₂))) : Prop :=
  ∃ (Ω V : Type) (_mΩ : MeasurableSpace Ω) (_mV : MeasurableSpace V) (P : Measure Ω) (s : Ω → S) (Y₂ : J → Ω → O₂) (Y' : J → Ω → O₁) (U : Ω → V),
    IsProbabilityMeasure P ∧ KF003.CausalGarbling P s Y₂ U Y' ∧ P.map (fun ω => (s ω, KF003.path Y₂ ω)) = L₂ ∧
      P.map s = L₁.map Prod.fst ∧ P.map (KF003.path Y') = L₁.map Prod.snd

end Altered

/-! ### Question 1 -/

/-- The rises of the staircase: positive where the sine is. -/
noncomputable def stair (θ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..θ, max (Real.sin u) 0

theorem stair_facts : Continuous stair ∧ Monotone stair ∧ stair 0 = 0 ∧ ∀ n : ℕ,
    stair (n * (2 * Real.pi) + 5 / 4 * Real.pi) = stair (n * (2 * Real.pi) + 3 / 2 * Real.pi) ∧
      stair (n * (2 * Real.pi) + 1 / 4 * Real.pi) < stair (n * (2 * Real.pi) + 1 / 2 * Real.pi) := by
  have hc : Continuous fun u => max (Real.sin u) 0 := by fun_prop
  have hi : ∀ a b, IntervalIntegrable (fun u => max (Real.sin u) 0) volume a b := fun a b => hc.intervalIntegrable a b
  have hsub : ∀ a b, stair b - stair a = ∫ u in a..b, max (Real.sin u) 0 := fun a b => intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a)
  have hπ := Real.pi_pos
  refine ⟨intervalIntegral.continuous_primitive hi 0, fun a b hab => ?_, by simp [stair], fun n => ⟨?_, ?_⟩⟩
  · have := hsub a b
    have h0 : 0 ≤ ∫ u in a..b, max (Real.sin u) 0 := intervalIntegral.integral_nonneg hab fun u _ => le_max_right _ _
    linarith
  · have h1 := hsub (n * (2 * Real.pi) + 5 / 4 * Real.pi) (n * (2 * Real.pi) + 3 / 2 * Real.pi)
    have h2 : ∫ u in (n * (2 * Real.pi) + 5 / 4 * Real.pi)..(n * (2 * Real.pi) + 3 / 2 * Real.pi), max (Real.sin u) 0
        = ∫ u in (n * (2 * Real.pi) + 5 / 4 * Real.pi)..(n * (2 * Real.pi) + 3 / 2 * Real.pi), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le (by linarith)] at hu
      have : Real.sin u ≤ 0 := by
        rw [← Real.sin_sub_nat_mul_two_pi u n, ← Real.sin_sub_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hu.2]) (by linarith [hu.1])
      exact max_eq_right this
    rw [h2, intervalIntegral.integral_zero] at h1
    linarith
  · have h1 := hsub (n * (2 * Real.pi) + 1 / 4 * Real.pi) (n * (2 * Real.pi) + 1 / 2 * Real.pi)
    have h2 : 0 < ∫ u in (n * (2 * Real.pi) + 1 / 4 * Real.pi)..(n * (2 * Real.pi) + 1 / 2 * Real.pi), max (Real.sin u) 0 := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hi _ _) (fun u hu => ?_) (by linarith)
      refine lt_max_of_lt_left ?_
      rw [← Real.sin_sub_nat_mul_two_pi u n]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2])
    linarith

/-- NC-J01. H2′ follows from nothing else in the corollary, and nothing is lost without it. For every signal with positive variance at `t`
there is a causally ordered sweep on `(0, ∞)` with continuous error that has infinitely many plateaus separated by strict descents. -/
theorem ncJ01_infinitely_many_plateaus (ρ : Measure (ℝ → ℝ)) [hρ : IsProbabilityMeasure ρ] (hZ : ∀ t, MemLp (fun x : ℝ → ℝ => x t) 2 ρ) (t : ℝ)
    (hv : 0 < ∫ x, (x t - ∫ y, y t ∂ρ) ^ 2 ∂ρ) :
    ∃ L : ℝ → Measure ((ℝ → ℝ) × (ℝ → Bool × ℝ)), (∀ θ₁ ∈ Ioi (0 : ℝ), ∀ θ₂ ∈ Ioi (0 : ℝ), θ₁ < θ₂ → CausalLE (L θ₁) (L θ₂)) ∧
      ContinuousOn (fun θ => phaseErr (L θ) (fun t => Iic t) t) (Ioi 0) ∧ ¬ FinitelyManyPieces (Ioi 0) (fun θ => phaseErr (L θ) (fun t => Iic t) t) := by
  obtain ⟨hc, hm, h0, hn⟩ := stair_facts
  set v := ∫ x, (x t - ∫ y, y t ∂ρ) ^ 2 ∂ρ
  have hpos : ∀ θ ∈ Ioi (0 : ℝ), 0 ≤ stair θ := fun θ hθ => h0 ▸ hm (le_of_lt hθ)
  have hanti : AntitoneOn (fun θ => (1 + stair θ)⁻¹) (Ioi 0) := fun a ha b hb hab =>
    inv_anti₀ (by linarith [hpos a ha]) (by linarith [hm hab])
  obtain ⟨L, -, hord, herr⟩ := realisation ρ hZ hanti fun θ hθ => ⟨inv_nonneg.2 (by linarith [hpos θ hθ]), inv_le_one_of_one_le₀ (by linarith [hpos θ hθ])⟩
  have e : ∀ θ ∈ Ioi (0 : ℝ), phaseErr (L θ) (fun t => Iic t) t = (1 + stair θ)⁻¹ * v := fun θ hθ => herr θ hθ t
  refine ⟨L, hord, ?_, ?_⟩
  · refine ContinuousOn.congr (fun θ hθ => ?_) e
    have h1 : ContinuousAt (fun θ => 1 + stair θ) θ := (continuous_const.add hc).continuousAt
    exact ((h1.inv₀ (show (1 + stair θ) ≠ 0 by linarith [hpos θ hθ])).mul continuousAt_const).continuousWithinAt
  · rintro ⟨E, hE⟩
    have hπ := Real.pi_pos
    -- beyond all break points
    obtain ⟨n, hn'⟩ := exists_nat_gt (∑ e ∈ E, |e|)
    have hbig : ∀ e ∈ E, e < n * (2 * Real.pi) := fun e he => by
      have h1 : |e| ≤ ∑ e ∈ E, |e| := Finset.single_le_sum (fun i _ => abs_nonneg i) he
      have h2 : (n : ℝ) * 1 ≤ n * (2 * Real.pi) := mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) n.cast_nonneg
      linarith [le_abs_self e]
    have hn0 : (0 : ℝ) ≤ n * (2 * Real.pi) := by positivity
    set a := (n : ℝ) * (2 * Real.pi)
    have mem : ∀ c : ℝ, 0 < c → c < 2 → a + c * Real.pi ∈ Ioo a (a + 2 * Real.pi) := fun c h1 h2 => ⟨by nlinarith, by nlinarith⟩
    have m1 := mem (1 / 4) (by norm_num) (by norm_num)
    have m2 := mem (1 / 2) (by norm_num) (by norm_num)
    have m3 := mem (5 / 4) (by norm_num) (by norm_num)
    have m4 := mem (3 / 2) (by norm_num) (by norm_num)
    have hD : Ioo a (a + 2 * Real.pi) ⊆ Ioi 0 := fun θ hθ => hn0.trans_lt hθ.1
    obtain ⟨p1, p2⟩ := hn n
    have q1 : phaseErr (L (a + 5 / 4 * Real.pi)) (fun t => Iic t) t = phaseErr (L (a + 3 / 2 * Real.pi)) (fun t => Iic t) t := by
      rw [e _ (hD m3), e _ (hD m4), p1]
    have q2 : phaseErr (L (a + 1 / 2 * Real.pi)) (fun t => Iic t) t < phaseErr (L (a + 1 / 4 * Real.pi)) (fun t => Iic t) t := by
      rw [e _ (hD m1), e _ (hD m2)]
      exact mul_lt_mul_of_pos_right (inv_strictAnti₀ (by linarith [hpos _ (hD m1)]) (by linarith)) hv
    rcases hE a (a + 2 * Real.pi) (by linarith) hD (fun e he h => absurd h.1 (not_lt.2 (hbig e he).le)) with h | h | h
    · exact (h m3 m4 (by linarith)).ne q1
    · exact (h m3 m4 (by linarith)).ne' q1
    · exact q2.ne (h _ m2 _ m1)

/-- NC-J02. Without continuity the right end may be closed: a causally ordered sweep on `(0, 1)` whose failure set is `(0, 1/2]`, which is
not relatively open. -/
theorem ncJ02_closed_end (ρ : Measure (ℝ → ℝ)) [hρ : IsProbabilityMeasure ρ] (hZ : ∀ t, MemLp (fun x : ℝ → ℝ => x t) 2 ρ) (t : ℝ)
    (hv : 0 < ∫ x, (x t - ∫ y, y t ∂ρ) ^ 2 ∂ρ) :
    ∃ (L : ℝ → Measure ((ℝ → ℝ) × (ℝ → Bool × ℝ))) (R : ℝ), 0 < R ∧ (∀ θ₁ ∈ Ioo (0 : ℝ) 1, ∀ θ₂ ∈ Ioo (0 : ℝ) 1, θ₁ < θ₂ → CausalLE (L θ₁) (L θ₂)) ∧
      failureSet (Ioo 0 1) (fun θ => phaseErr (L θ) (fun t => Iic t) t) R = Ioc 0 (1 / 2) ∧
      ¬ ∃ U, IsOpen U ∧ Ioc (0 : ℝ) (1 / 2) = Ioo 0 1 ∩ U := by
  set v := ∫ x, (x t - ∫ y, y t ∂ρ) ^ 2 ∂ρ
  have hanti : AntitoneOn (fun θ : ℝ => if θ ≤ 1 / 2 then (1 : ℝ) else 0) (Ioo 0 1) := fun a _ b _ hab => by
    by_cases hb : b ≤ 1 / 2
    · simp only [hb, hab.trans hb, ite_true, le_refl]
    · simp only [hb, ite_false]; split_ifs <;> norm_num
  obtain ⟨L, -, hord, herr⟩ := realisation ρ hZ hanti fun θ _ => by split_ifs <;> norm_num
  refine ⟨L, v / 2, by positivity, hord, ?_, ?_⟩
  · ext θ
    constructor
    · rintro ⟨hθ, h⟩
      simp only [herr θ hθ t] at h
      refine ⟨hθ.1, ?_⟩
      by_contra hcon
      simp only [hcon, ite_false, zero_mul] at h
      linarith
    · intro hθ
      have hD : θ ∈ Ioo (0 : ℝ) 1 := ⟨hθ.1, by linarith [hθ.2]⟩
      refine ⟨hD, ?_⟩
      simp only [herr θ hD t, hθ.2, ite_true, one_mul]
      change v / 2 < v
      linarith
  · rintro ⟨U, hU, e⟩
    have h1 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∩ U := e ▸ ⟨by norm_num, le_rfl⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU _ h1.2
    have h2 : (1 / 2 : ℝ) + min (ε / 2) (1 / 4) ∈ Ioo (0 : ℝ) 1 ∩ U := by
      have a1 : min (ε / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
      have a2 : min (ε / 2) (1 / 4) ≤ ε / 2 := min_le_left _ _
      have a3 : 0 < min (ε / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
      refine ⟨⟨by linarith, by linarith⟩, hb ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos a3]
      linarith
    rw [← e] at h2
    have a3 : 0 < min (ε / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
    linarith [h2.2]

/-- NC-J03. On a domain with its left end the printed form `(θ₋, x)` is wrong: for `P = 1 - θ` on `[0, 1)` the failure set is `[0, 1/2)`. -/
theorem ncJ03_left_end : AntitoneOn (fun θ : ℝ => 1 - θ) (Ico 0 1) ∧ ContinuousOn (fun θ : ℝ => 1 - θ) (Ico 0 1) ∧
    failureSet (Ico 0 1) (fun θ : ℝ => 1 - θ) (1 / 2) = Ico 0 (1 / 2) ∧ ∀ y, failureSet (Ico 0 1) (fun θ : ℝ => 1 - θ) (1 / 2) ≠ Ioo 0 y := by
  have e : failureSet (Ico 0 1) (fun θ : ℝ => 1 - θ) (1 / 2) = Ico 0 (1 / 2) := by
    ext θ
    simp only [failureSet, mem_ofPred_eq, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, by linarith⟩
  refine ⟨fun a _ b _ h => by simp only; linarith, by fun_prop, e, fun y h => ?_⟩
  rw [e] at h
  have : (0 : ℝ) ∈ Ioo 0 y := h ▸ ⟨le_rfl, by norm_num⟩
  exact lt_irrefl _ this.1

/-- NC-J04. `P ≥ R` in place of `P > R`: on a plateau at height `R` the two sets differ by the whole plateau; off plateaus, by the end. -/
theorem ncJ04_strictness :
    (failureSet (Ioo 0 1) (fun θ : ℝ => max (1 - θ) (1 / 2)) (1 / 2) = Ioo 0 (1 / 2) ∧
      {θ : ℝ | θ ∈ Ioo (0 : ℝ) 1 ∧ 1 / 2 ≤ max (1 - θ) (1 / 2)} = Ioo 0 1) ∧
    failureSet (Ioo 0 1) (fun θ : ℝ => 1 - θ) (1 / 2) = Ioo 0 (1 / 2) ∧ {θ : ℝ | θ ∈ Ioo (0 : ℝ) 1 ∧ 1 / 2 ≤ 1 - θ} = Ioc 0 (1 / 2) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ext θ <;> simp only [failureSet, mem_ofPred_eq, mem_Ioo, mem_Ioc, lt_max_iff, lt_irrefl, or_false, le_max_iff, le_refl, or_true, and_true]
  all_goals
    constructor
    · intro h; constructor <;> linarith [h.1.1, h.1.2, h.2]
    · intro h; exact ⟨⟨h.1, by linarith [h.2]⟩, by linarith [h.2]⟩

/-! ### The order -/

/-- The control sweep: the better of the two observations is seen with probability `1 - tent θ`. -/
noncomputable def tentCurve (θ : ℝ) : ℝ :=
  max 0 (1 - |θ|)

theorem tentCurve_facts : Continuous tentCurve ∧ (∀ θ, 0 ≤ 1 - tentCurve θ ∧ 1 - tentCurve θ ≤ 1) ∧
    HasWindow univ (failureSet univ (fun θ => tentCurve θ * (1 / 4)) (1 / 8)) := by
  refine ⟨by unfold tentCurve; fun_prop, fun θ => ⟨sub_nonneg.2 (max_le zero_le_one (by linarith [abs_nonneg θ])), sub_le_self _ (le_max_left _ _)⟩, 0,
    ⟨mem_univ _, by norm_num [tentCurve]⟩, ⟨-1, mem_univ _, fun h => ?_, by norm_num⟩, 1, mem_univ _, fun h => ?_, by norm_num⟩
  · have := h.2; norm_num [tentCurve] at this
  · have := h.2; norm_num [tentCurve] at this

section Bits

/-- Independent fair bits, one for every integer time. -/
noncomputable def bits : Measure (ℤ → Bool) :=
  Measure.infinitePi fun _ => coin (1 / 2)

instance bitsCoin : IsProbabilityMeasure (coin (1 / 2)) := coin_prob (by norm_num) (by norm_num)

instance bitsProb : IsProbabilityMeasure bits := by unfold bits; infer_instance

/-- A bit as a number. -/
def bit (b : Bool) : ℝ :=
  if b then 1 else 0

theorem bit_measurable : Measurable bit := .of_discrete

theorem fair_moments {S : Type*} [mS : MeasurableSpace S] {ρ : Measure S} [hρ : IsProbabilityMeasure ρ] {X : S → Bool} (hX : Measurable X)
    (h : ρ.map X = coin (1 / 2)) : MemLp (fun s => bit (X s)) 2 ρ ∧ ∫ s, (bit (X s) - ∫ s', bit (X s') ∂ρ) ^ 2 ∂ρ = 1 / 4 := by
  have hm : Measurable fun s => bit (X s) := bit_measurable.comp hX
  have hb : ∀ b, ‖bit b‖ ≤ 1 := fun b => by cases b <;> simp [bit]
  have hi : ∀ f : Bool → ℝ, ∫ s, f (X s) ∂ρ = 1 / 2 * f true + 1 / 2 * f false := fun f => by
    rw [← integral_map (φ := X) hX.aemeasurable (Measurable.of_discrete (f := f)).aestronglyMeasurable, h, coin, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top) ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  refine ⟨MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun s => hb _), ?_⟩
  have h1 := hi bit
  norm_num [bit] at h1
  have h2 := hi fun b => (bit b - 1 / 2) ^ 2
  norm_num [bit] at h2
  simp only [bit]
  rw [h1]
  convert h2 using 2

theorem bits_eval (t : ℤ) : bits.map (fun s => s t) = coin (1 / 2) := Measure.infinitePi_map_eval _ t

/-- A bit is independent of any set of other bits. -/
theorem bits_indep {t : ℤ} {B : Set ℤ} (h : t ∉ B) :
    Indep (KF003.sig fun s : ℤ → Bool => s t) (⨆ j ∈ B, KF003.sig fun s : ℤ → Bool => s j) bits := by
  have hi : iIndepFun (fun (j : ℤ) (s : ℤ → Bool) => s j) bits := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun j => measurable_pi_apply j)]
    simp only [bits_eval]
    exact Measure.map_id
  have := indep_iSup_of_disjoint (fun j => (measurable_pi_apply j).comap_le) hi (S := {t}) (T := B) (disjoint_singleton_left.2 h)
  simp only [mem_singleton_iff, iSup_iSup_eq_left] at this
  exact this

end Bits

/-- NC-J05. **Causality is essential** (compare Counterexample 7.12). The signal is a sequence of fair bits; the observer is told by a coin
whether the bits arrive at once or one step late. Whole paths of any two members can be made from each other, with joint laws and joint
independence intact; the error is continuous in `θ`, and its failure set is a window. -/
theorem ncJ05_causality : ∃ L : ℝ → Measure ((ℤ → Bool) × (ℤ → Bool × Bool)), (∀ θ₁ θ₂, WholePathLE (L θ₁) (L θ₂)) ∧
    Continuous (fun θ => err (L θ) (Iic 0) fun s => bit (s 0)) ∧
    HasWindow univ (failureSet univ (fun θ => err (L θ) (Iic 0) fun s => bit (s 0)) (1 / 8)) := by
  obtain ⟨hcont, h01, hwin⟩ := tentCurve_facts
  set a : ℤ → (ℤ → Bool) → Bool := fun j s => s j
  set r : ℤ → (ℤ → Bool) → Bool := fun j s => s (j - 1)
  have ha : ∀ j, Measurable (a j) := fun j => measurable_pi_apply j
  have hr : ∀ j, Measurable (r j) := fun j => measurable_pi_apply _
  have hY := switch_measurable ha hr
  have hm : Measurable fun w : (ℤ → Bool) × Bool => (w.1, KF003.path (switch a r) w) := measurable_fst.prodMk (KF003.measurable_path hY)
  obtain ⟨f1, f2⟩ := fair_moments (ρ := bits) (X := fun s => s 0) (measurable_pi_apply 0) (bits_eval 0)
  have hz : Measurable fun s : ℤ → Bool => bit (s 0) := bit_measurable.comp (measurable_pi_apply 0)
  have hind : IndepFun (fun s => bit (a 0 s)) (fun s => (Iic (0 : ℤ)).domRestrict (KF003.path r s)) bits := by
    have h := bits_indep (t := 0) (B := Iio 0) (by simp)
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h ?_) ?_
    · change KF003.sig _ ≤ _
      rw [KF003.sig_restrict]
      exact iSup₂_le fun j hj => le_iSup₂_of_le (j - 1) (show j - 1 < 0 by have : j ≤ 0 := hj; omega) le_rfl
    · exact (bit_measurable.comp (comap_measurable _)).comap_le
  have herr : ∀ θ, err (((bits.prod (coin (1 - tentCurve θ))).map fun w => (w.1, KF003.path (switch a r) w))) (Iic 0) (fun s => bit (s 0))
      = tentCurve θ * (1 / 4) := fun θ => by
    have hc := coin_prob (h01 θ).1 (h01 θ).2
    have h2 := err_of_process (μ := bits.prod (coin (1 - tentCurve θ))) (s := Prod.fst) (Y := switch a r) measurable_fst hY hz
      (f1.comp_measurePreserving measurePreserving_fst) (Iic 0)
    have h3 := switch_mse (ρ := bits) ha hr (h01 θ).1 (h01 θ).2 (A := Iic 0) (j₀ := 0) self_mem_Iic bit_measurable f1 hind
    rw [sub_sub_cancel] at h3
    rw [← f2]
    exact h2.trans h3
  refine ⟨fun θ => (bits.prod (coin (1 - tentCurve θ))).map fun w => (w.1, KF003.path (switch a r) w), fun θ₁ θ₂ => ?_, ?_, ?_⟩
  · have hc₁ := coin_prob (h01 θ₁).1 (h01 θ₁).2
    have hc₂ := coin_prob (h01 θ₂).1 (h01 θ₂).2
    set Q := bits.prod (coin (1 - tentCurve θ₂))
    -- the whole path shows all bits; a fresh coin then delays them or not
    set dec : (ℤ → Bool × Bool) → ℤ → Bool := fun f j => if (f 0).1 then (f j).2 else (f (j + 1)).2
    have hdec : Measurable dec := Measurable.of_eval fun j => Measurable.ite
      ((measurable_fst.comp (measurable_pi_apply 0)) (measurableSet_singleton true)) (measurable_snd.comp (measurable_pi_apply j)) (measurable_snd.comp (measurable_pi_apply _))
    have hd : ∀ w, dec (KF003.path (switch a r) w) = w.1 := fun w => by
      obtain ⟨s, b⟩ := w
      funext j
      cases b <;> simp [dec, KF003.path, switch, a, r]
    set Y' : ℤ → ((ℤ → Bool) × Bool) × Bool → Bool × Bool := fun j w => switch a r j (dec (KF003.path (switch a r) w.1), w.2)
    have m0 : Measurable fun w : ((ℤ → Bool) × Bool) × Bool => (dec (KF003.path (switch a r) w.1), w.2) :=
      (hdec.comp ((KF003.measurable_path hY).comp measurable_fst)).prodMk measurable_snd
    refine ⟨((ℤ → Bool) × Bool) × Bool, Bool, inferInstance, inferInstance, Q.prod (coin (1 - tentCurve θ₁)), fun w => w.1.1, fun j w => switch a r j w.1, Y',
      Prod.snd, inferInstance, ⟨measurable_fst.comp measurable_fst, (KF003.measurable_path hY).comp measurable_fst, measurable_snd,
        KF003.measurable_path fun j => (hY j).comp m0, ?_, ?_⟩, ?_, ?_⟩
    · exact (indepFun_prod (μ := Q) (ν := coin (1 - tentCurve θ₁)) (X := fun w => (w.1, KF003.path (switch a r) w)) (Y := id) hm measurable_id).symm
    · refine measurable_iff_comap_le.1 ?_
      have m1 : Measurable[KF003.sig (KF003.path fun j (w : ((ℤ → Bool) × Bool) × Bool) => switch a r j w.1) ⊔ KF003.sig (Prod.snd : ((ℤ → Bool) × Bool) × Bool → Bool)]
          fun w : ((ℤ → Bool) × Bool) × Bool => (dec (KF003.path (switch a r) w.1), w.2) :=
        Measurable.prodMk (hdec.comp (measurable_iff_comap_le.2 le_sup_left)) (measurable_iff_comap_le.2 le_sup_right)
      exact (KF003.measurable_path hY).comp m1
    · have := (measurePreserving_fst (μ := Q) (ν := coin (1 - tentCurve θ₁))).map_eq
      beta_reduce
      conv_rhs => rw [show bits.prod (coin (1 - tentCurve θ₂)) = Q from rfl, ← this]
      rw [Measure.map_map hm measurable_fst]
      rfl
    · have hmp := (measurePreserving_fst (μ := bits) (ν := coin (1 - tentCurve θ₂))).prod (MeasurePreserving.id (coin (1 - tentCurve θ₁)))
      beta_reduce
      conv_rhs => rw [← hmp.map_eq]
      rw [Measure.map_map hm hmp.measurable]
      congr 1
      funext w
      simp only [Function.comp_apply, Prod.map, id, Prod.mk.injEq, true_and]
      funext j
      simp only [KF003.path, Y', hd]
  · rw [show (fun θ => err (((bits.prod (coin (1 - tentCurve θ))).map fun w => (w.1, KF003.path (switch a r) w))) (Iic 0) fun s => bit (s 0))
      = fun θ => tentCurve θ * (1 / 4) from funext herr]
    exact hcont.mul continuous_const
  · rw [show (fun θ => err (((bits.prod (coin (1 - tentCurve θ))).map fun w => (w.1, KF003.path (switch a r) w))) (Iic 0) fun s => bit (s 0))
      = fun θ => tentCurve θ * (1 / 4) from funext herr]
    exact hwin

/-- NC-J06. With `U` independent of the signal alone every pair is ordered both ways, the error is continuous, and the failure set is a
window. The observation carries a private fair bit `k`; `U` holds the sum of `k` and the signal bit. -/
theorem ncJ06_signal_independence : ∃ L : ℝ → Measure (Bool × (Unit → Bool × (Bool × Bool))), (∀ θ₁ θ₂, SignalIndepLE (L θ₁) (L θ₂)) ∧
    Continuous (fun θ => err (L θ) univ bit) ∧ HasWindow univ (failureSet univ (fun θ => err (L θ) univ bit) (1 / 8)) := by
  obtain ⟨hcont, h01, hwin⟩ := tentCurve_facts
  set fair : Measure Bool := coin (1 / 2)
  set a : Unit → Bool × Bool → Bool × Bool := fun _ s => (s.2, s.1)
  set r : Unit → Bool × Bool → Bool × Bool := fun _ s => (s.2, false)
  have ha : ∀ j, Measurable (a j) := fun _ => .of_discrete
  have hr : ∀ j, Measurable (r j) := fun _ => .of_discrete
  have hY := switch_measurable ha hr
  have hm : Measurable fun w : (Bool × Bool) × Bool => (w.1.1, KF003.path (switch a r) w) := (measurable_fst.comp measurable_fst).prodMk (KF003.measurable_path hY)
  have hfst : (fair.prod fair).map (fun s : Bool × Bool => s.1) = coin (1 / 2) := (measurePreserving_fst (μ := fair) (ν := fair)).map_eq
  obtain ⟨f1, f2⟩ := fair_moments (ρ := fair.prod fair) (X := fun s => s.1) measurable_fst hfst
  have hind : IndepFun (fun s : Bool × Bool => bit (a () s).2) (fun s => (univ : Set Unit).domRestrict (KF003.path r s)) (fair.prod fair) :=
    indepFun_prod (μ := fair) (ν := fair) (X := bit) (Y := fun k => (univ : Set Unit).domRestrict fun _ => (k, false)) bit_measurable .of_discrete
  have herr : ∀ θ, err (((fair.prod fair).prod (coin (1 - tentCurve θ))).map fun w => (w.1.1, KF003.path (switch a r) w)) univ bit
      = tentCurve θ * (1 / 4) := fun θ => by
    have hc := coin_prob (h01 θ).1 (h01 θ).2
    have h2 := err_of_process (μ := (fair.prod fair).prod (coin (1 - tentCurve θ))) (s := fun w => w.1.1) (Y := switch a r) (z := bit)
      (measurable_fst.comp measurable_fst) hY bit_measurable (f1.comp_measurePreserving measurePreserving_fst) univ
    have h3 := switch_mse (ρ := fair.prod fair) ha hr (h01 θ).1 (h01 θ).2 (A := univ) (j₀ := ()) (mem_univ _) (φ := fun o => bit o.2) .of_discrete f1 hind
    rw [sub_sub_cancel] at h3
    rw [← f2]
    exact h2.trans h3
  refine ⟨fun θ => ((fair.prod fair).prod (coin (1 - tentCurve θ))).map fun w => (w.1.1, KF003.path (switch a r) w), fun θ₁ θ₂ => ?_, ?_, ?_⟩
  · have hc₁ := coin_prob (h01 θ₁).1 (h01 θ₁).2
    have hc₂ := coin_prob (h01 θ₂).1 (h01 θ₂).2
    set c₁ := coin (1 - tentCurve θ₁)
    set c₂ := coin (1 - tentCurve θ₂)
    -- coordinates: the signal bit, then the private bit, the coin of `Y₂`, the fresh coin
    set P := fair.prod (fair.prod (c₂.prod c₁))
    have hassoc : ∀ c : Measure Bool, IsProbabilityMeasure c → MeasurePreserving (fun w : Bool × (Bool × Bool) => ((w.1, w.2.1), w.2.2)) (fair.prod (fair.prod c))
        ((fair.prod fair).prod c) := fun c hc => (measurePreserving_prodAssoc fair fair c).symm MeasurableEquiv.prodAssoc
    have p2 : MeasurePreserving (fun w : Bool × (Bool × (Bool × Bool)) => ((w.1, w.2.1), w.2.2.1)) P ((fair.prod fair).prod c₂) :=
      (hassoc c₂ hc₂).comp ((MeasurePreserving.id fair).prod ((MeasurePreserving.id fair).prod measurePreserving_fst))
    have p1 : MeasurePreserving (fun w : Bool × (Bool × (Bool × Bool)) => ((w.1, w.2.1), w.2.2.2)) P ((fair.prod fair).prod c₁) :=
      (hassoc c₁ hc₁).comp ((MeasurePreserving.id fair).prod ((MeasurePreserving.id fair).prod measurePreserving_snd))
    -- adding the signal bit to the private bit preserves the measure
    have hflip : ∀ b : Bool, MeasurePreserving (fun k => xor b k) fair fair := fun b => ⟨.of_discrete, by
      cases b
      · simp
      · simp only [fair, coin, Bool.true_xor]
        rw [Measure.map_add _ _ .of_discrete, Measure.map_smul _ (Measurable.of_discrete).aemeasurable, Measure.map_smul _ (Measurable.of_discrete).aemeasurable,
          Measure.map_dirac' .of_discrete, Measure.map_dirac' .of_discrete, add_comm]
        norm_num⟩
    have hT : MeasurePreserving (fun w : Bool × (Bool × (Bool × Bool)) => (w.1, (xor w.1 w.2.1, w.2.2))) P P :=
      (MeasurePreserving.id fair).skew_product (g := fun (b : Bool) (w : Bool × (Bool × Bool)) => (xor b w.1, w.2)) .of_discrete
        (Eventually.of_forall fun b => ((hflip b).prod (MeasurePreserving.id (c₂.prod c₁))).map_eq)
    have hUs : IndepFun (fun w : Bool × (Bool × (Bool × Bool)) => (xor w.1 w.2.1, w.2.2.2)) (fun w => w.1) P := by
      have h : IndepFun (fun w : Bool × (Bool × (Bool × Bool)) => (w.2.1, w.2.2.2)) (fun w => w.1) P :=
        (indepFun_prod (μ := fair) (ν := fair.prod (c₂.prod c₁)) (X := id) (Y := fun w => (w.1, w.2.2)) measurable_id .of_discrete).symm
      have h1 := (indepFun_iff_measure_inter_preimage_eq_mul.1 h)
      refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun A B hA hB => ?_
      have hA' : MeasurableSet ((fun w : Bool × (Bool × (Bool × Bool)) => (w.2.1, w.2.2.2)) ⁻¹' A) := .of_discrete
      have hB' : MeasurableSet ((fun w : Bool × (Bool × (Bool × Bool)) => w.1) ⁻¹' B) := .of_discrete
      have h2 := h1 A B hA hB
      rw [← hT.measure_preimage (hA'.inter hB').nullMeasurableSet, ← hT.measure_preimage hA'.nullMeasurableSet, ← hT.measure_preimage hB'.nullMeasurableSet] at h2
      exact h2
    set out : (Bool × (Bool × Bool)) × (Bool × Bool) → Bool × (Bool × Bool) := fun o => (o.2.2, (o.1.2.1, if o.2.2 then xor o.2.1 o.1.2.1 else false))
    have hout : ∀ w : Bool × (Bool × (Bool × Bool)), out (switch a r () ((w.1, w.2.1), w.2.2.1), (xor w.1 w.2.1, w.2.2.2)) = switch a r () ((w.1, w.2.1), w.2.2.2) := by
      rintro ⟨s, k, c, u⟩
      cases s <;> cases k <;> cases c <;> cases u <;> rfl
    refine ⟨Bool × (Bool × (Bool × Bool)), Bool × Bool, inferInstance, inferInstance, P, fun w => w.1, fun j w => switch a r j ((w.1, w.2.1), w.2.2.1),
      fun j w => switch a r j ((w.1, w.2.1), w.2.2.2), fun w => (xor w.1 w.2.1, w.2.2.2), inferInstance, measurable_fst, fun _ => .of_discrete, fun _ => .of_discrete,
      .of_discrete, hUs, fun t => ?_, ?_, ?_⟩
    · refine iSup₂_le fun j hj => ?_
      have m1 : Measurable[KF003.obsField (fun j (w : Bool × (Bool × (Bool × Bool))) => switch a r j ((w.1, w.2.1), w.2.2.1)) (Iic t) ⊔
          KF003.sig fun w : Bool × (Bool × (Bool × Bool)) => (xor w.1 w.2.1, w.2.2.2)]
          fun w : Bool × (Bool × (Bool × Bool)) => (switch a r () ((w.1, w.2.1), w.2.2.1), (xor w.1 w.2.1, w.2.2.2)) :=
        Measurable.prodMk (measurable_iff_comap_le.2 (le_sup_of_le_left (le_iSup₂_of_le () hj le_rfl))) (measurable_iff_comap_le.2 le_sup_right)
      have m2 := (Measurable.of_discrete (f := out)).comp m1
      have e : (out ∘ fun w : Bool × (Bool × (Bool × Bool)) => (switch a r () ((w.1, w.2.1), w.2.2.1), (xor w.1 w.2.1, w.2.2.2)))
          = fun w => switch a r j ((w.1, w.2.1), w.2.2.2) := funext hout
      rw [e] at m2
      exact measurable_iff_comap_le.1 m2
    · beta_reduce
      conv_rhs => rw [show (fair.prod fair).prod (coin (1 - tentCurve θ₂)) = (fair.prod fair).prod c₂ from rfl, ← p2.map_eq]
      rw [Measure.map_map hm p2.measurable]
      rfl
    · beta_reduce
      conv_rhs => rw [show (fair.prod fair).prod (coin (1 - tentCurve θ₁)) = (fair.prod fair).prod c₁ from rfl, ← p1.map_eq]
      rw [Measure.map_map hm p1.measurable]
      rfl
  · simp only [herr]
    exact hcont.mul continuous_const
  · simp only [herr]
    exact hwin

/-- NC-J07. With the laws of the signal and of `Y'` taken one by one every pair is ordered both ways, and the failure set is a window:
`Y'` may observe an independent copy of the signal. -/
theorem ncJ07_separate_laws : ∃ L : ℝ → Measure (Bool × (Unit → Bool × Bool)), (∀ θ₁ θ₂, SeparateLawsLE (L θ₁) (L θ₂)) ∧
    Continuous (fun θ => err (L θ) univ bit) ∧ HasWindow univ (failureSet univ (fun θ => err (L θ) univ bit) (1 / 8)) := by
  obtain ⟨hcont, h01, hwin⟩ := tentCurve_facts
  set fair : Measure Bool := coin (1 / 2)
  set a : Unit → Bool → Bool := fun _ s => s
  have ha : ∀ j, Measurable (a j) := fun _ => .of_discrete
  set Y : Unit → Bool × Bool → Bool × Bool := switch a fun _ _ => false
  have hY : ∀ j, Measurable (Y j) := fun _ => .of_discrete
  have hm : Measurable fun w : Bool × Bool => (w.1, KF003.path Y w) := measurable_fst.prodMk (KF003.measurable_path hY)
  obtain ⟨f1, f2⟩ := fair_moments (ρ := fair) (X := id) measurable_id Measure.map_id
  have herr : ∀ θ, err ((fair.prod (coin (1 - tentCurve θ))).map fun w => (w.1, KF003.path Y w)) univ bit = tentCurve θ * (1 / 4) := fun θ => by
    have hc := coin_prob (h01 θ).1 (h01 θ).2
    have h2 := err_of_process (μ := fair.prod (coin (1 - tentCurve θ))) (s := Prod.fst) (Y := Y) (z := bit) measurable_fst hY bit_measurable
      (f1.comp_measurePreserving measurePreserving_fst) univ
    have h3 := switch_mse (ρ := fair) (r := fun _ _ => false) ha (fun _ => .of_discrete) (h01 θ).1 (h01 θ).2 (A := univ) (j₀ := ()) (mem_univ _) (φ := bit) bit_measurable f1
      (indepFun_const_right _ (fun _ : (univ : Set Unit) => false))
    rw [sub_sub_cancel] at h3
    rw [← f2]
    exact h2.trans h3
  refine ⟨fun θ => (fair.prod (coin (1 - tentCurve θ))).map fun w => (w.1, KF003.path Y w), fun θ₁ θ₂ => ?_, ?_, ?_⟩
  · have hc₁ := coin_prob (h01 θ₁).1 (h01 θ₁).2
    have hc₂ := coin_prob (h01 θ₂).1 (h01 θ₂).2
    set Q₁ := fair.prod (coin (1 - tentCurve θ₁))
    set Q₂ := fair.prod (coin (1 - tentCurve θ₂))
    have p1 := measurePreserving_snd (μ := Q₂) (ν := Q₁)
    have p2 := measurePreserving_fst (μ := Q₂) (ν := Q₁)
    refine ⟨(Bool × Bool) × (Bool × Bool), Bool × Bool, inferInstance, inferInstance, Q₂.prod Q₁, fun w => w.1.1, fun j w => Y j w.1, fun j w => Y j w.2,
      Prod.snd, inferInstance, ⟨.of_discrete, fun _ => .of_discrete, measurable_snd, fun _ => .of_discrete, ?_, fun t => ?_⟩, ?_, ?_, ?_⟩
    · exact (indepFun_prod (μ := Q₂) (ν := Q₁) (X := fun w => (w.1, KF003.path Y w)) (Y := id) hm measurable_id).symm
    · refine iSup₂_le fun j _ => le_sup_of_le_right ?_
      exact measurable_iff_comap_le.1 ((hY j).comp (measurable_iff_comap_le.2 le_rfl))
    · beta_reduce
      conv_rhs => rw [show fair.prod (coin (1 - tentCurve θ₂)) = Q₂ from rfl, ← p2.map_eq]
      rw [Measure.map_map hm p2.measurable]
      rfl
    · rw [Measure.map_map measurable_fst hm]
      exact ((measurePreserving_fst (μ := fair) (ν := coin (1 - tentCurve θ₂))).comp p2).map_eq.trans
        (measurePreserving_fst (μ := fair) (ν := coin (1 - tentCurve θ₁))).map_eq.symm
    · rw [Measure.map_map measurable_snd hm]
      conv_rhs => rw [show fair.prod (coin (1 - tentCurve θ₁)) = Q₁ from rfl, ← p1.map_eq]
      rw [Measure.map_map (measurable_snd.comp hm) p1.measurable]
      rfl
  · simp only [herr]
    exact hcont.mul continuous_const
  · simp only [herr]
    exact hwin

/-! ### Question 3 -/

section Reveal

/-- The bits at the times in `B` are observed when they occur; at other times the observer sees that nothing is shown. -/
noncomputable def reveal (B : Set ℤ) (u : ℤ) (s : ℤ → Bool) : Bool × Bool :=
  open Classical in if u ∈ B then (true, s u) else (false, false)

theorem reveal_measurable (B : Set ℤ) (u : ℤ) : Measurable (reveal B u) := by
  unfold reveal
  split_ifs
  · exact measurable_const.prodMk (measurable_pi_apply u)
  · exact measurable_const

/-- The joint law of the bits and the revealed bits, and the error at a time. -/
noncomputable def revealLaw (B : Set ℤ) : Measure ((ℤ → Bool) × (ℤ → Bool × Bool)) :=
  bits.map fun s => (s, KF003.path (reveal B) s)

noncomputable def revealErr (B : Set ℤ) (t : ℤ) : ℝ :=
  err (revealLaw B) (Iic t) fun s => bit (s t)

theorem revealErr_eq (B : Set ℤ) (t : ℤ) : (t ∈ B → revealErr B t = 0) ∧ (t ∉ B → revealErr B t = 1 / 4) := by
  obtain ⟨f1, f2⟩ := fair_moments (ρ := bits) (X := fun s => s t) (measurable_pi_apply t) (bits_eval t)
  have hz : Measurable fun s : ℤ → Bool => bit (s t) := bit_measurable.comp (measurable_pi_apply t)
  have hm : KF003.obsField (reveal B) (Iic t) ≤ MeasurableSpace.pi := iSup₂_le fun u _ => (reveal_measurable B u).comap_le
  have e : revealErr B t = KF003.mse bits (KF003.obsField (reveal B) (Iic t)) fun s => bit (s t) :=
    err_of_process (s := id) measurable_id (reveal_measurable B) hz f1 (Iic t)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [e]
    refine mse_of_known hm f1 (Measurable.stronglyMeasurable ?_)
    have h1 : Measurable[KF003.obsField (reveal B) (Iic t)] (reveal B t) := measurable_iff_comap_le.2 (le_iSup₂_of_le t self_mem_Iic le_rfl)
    have h2 := (bit_measurable.comp measurable_snd).comp h1
    have e2 : ((bit ∘ Prod.snd) ∘ reveal B t) = fun s => bit (s t) := funext fun s => by simp [reveal, h]
    rwa [e2] at h2
  · rw [e, mse_of_indep hm hz ?_, f2]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (bits_indep h) ?_) (bit_measurable.comp (comap_measurable _)).comap_le
    refine iSup₂_le fun u _ => ?_
    by_cases hu : u ∈ B
    · refine le_iSup₂_of_le u hu (measurable_iff_comap_le.1 ?_)
      have e3 : reveal B u = fun s => (true, s u) := funext fun s => by simp [reveal, hu]
      rw [e3]
      exact measurable_const.prodMk (comap_measurable _)
    · have e3 : reveal B u = fun _ => (false, false) := funext fun s => by simp [reveal, hu]
      rw [e3, KF003.sig, MeasurableSpace.comap_const]
      exact bot_le

/-- Revealing less is a causal garbling. -/
theorem reveal_causal {B B' : Set ℤ} (h : B ⊆ B') : CausalLE (revealLaw B) (revealLaw B') := by
  have hu : ∀ u, Measurable[KF003.sig (reveal B' u)] (reveal B u) := fun u => by
    by_cases hB : u ∈ B
    · have e : reveal B u = reveal B' u := funext fun s => by simp [reveal, hB, h hB]
      rw [e]
      exact comap_measurable _
    · have e : reveal B u = fun _ => (false, false) := funext fun s => by simp [reveal, hB]
      rw [e]
      exact measurable_const
  exact ⟨ℤ → Bool, Unit, inferInstance, inferInstance, bits, id, reveal B', reveal B, fun _ => (), inferInstance,
    ⟨measurable_id, reveal_measurable B', measurable_const, reveal_measurable B, indepFun_const_left _ _,
      fun t => le_sup_of_le_left (iSup₂_mono fun u _ => measurable_iff_comap_le.1 (hu u))⟩, rfl, rfl⟩

end Reveal

/-- NC-J08. An error read at a fixed fraction of a period that varies along the sweep need not follow the order. The first member shows the
bits at `2 mod 4` (period 4), the second those at `0 mod 2` (period 2). The first is a causal garbling of the second. Half way through its
own period the first has error 0 and the second 1/4. -/
theorem ncJ08_fixed_fraction : ∃ B₁ B₂ : Set ℤ, CausalLE (revealLaw B₁) (revealLaw B₂) ∧ (∀ t, revealErr B₁ (t + 4) = revealErr B₁ t) ∧
    (∀ t, revealErr B₂ (t + 2) = revealErr B₂ t) ∧ revealErr B₁ 2 = 0 ∧ revealErr B₂ 1 = 1 / 4 := by
  refine ⟨{u | u % 4 = 2}, {u | u % 2 = 0}, reveal_causal fun u (hu : u % 4 = 2) => show u % 2 = 0 by omega, fun t => ?_, fun t => ?_,
    (revealErr_eq _ _).1 (by simp), (revealErr_eq _ _).2 (by simp)⟩
  · by_cases h : t % 4 = 2
    · rw [(revealErr_eq _ t).1 h, (revealErr_eq _ (t + 4)).1 (show (t + 4) % 4 = 2 by omega)]
    · rw [(revealErr_eq _ t).2 h, (revealErr_eq _ (t + 4)).2 (show ¬ (t + 4) % 4 = 2 by omega)]
  · by_cases h : t % 2 = 0
    · rw [(revealErr_eq _ t).1 h, (revealErr_eq _ (t + 2)).1 (show (t + 2) % 2 = 0 by omega)]
    · rw [(revealErr_eq _ t).2 h, (revealErr_eq _ (t + 2)).2 (show ¬ (t + 2) % 2 = 0 by omega)]

theorem coords_memLp (B : Set ℤ) (t : ℤ) : MemLp (fun p : (ℤ → Bool) × (ℤ → Bool × Bool) => bit (p.1 t)) 2 (revealLaw B) :=
  (memLp_law (s := id) measurable_id (reveal_measurable B) (bit_measurable.comp (measurable_pi_apply t))).2
    (fair_moments (ρ := bits) (X := fun s => s t) (measurable_pi_apply t) (bits_eval t)).1

/-- NC-J09. Ordered averages do not give a causal order. Bits at `0 mod 4` against bits at odd times: over four steps the error of the second
is smaller in total, and neither is a causal garbling of the other. -/
theorem ncJ09_average_order : ∃ B₁ B₂ : Set ℤ, ∑ t ∈ Finset.range 4, revealErr B₂ t < ∑ t ∈ Finset.range 4, revealErr B₁ t ∧
    ¬ CausalLE (revealLaw B₁) (revealLaw B₂) ∧ ¬ CausalLE (revealLaw B₂) (revealLaw B₁) := by
  have a0 := (revealErr_eq {u | u % 4 = 0} 0).1 (by simp)
  have a1 := (revealErr_eq {u | u % 4 = 0} 1).2 (by simp)
  have a2 := (revealErr_eq {u | u % 4 = 0} 2).2 (by simp)
  have a3 := (revealErr_eq {u | u % 4 = 0} 3).2 (by simp)
  have b0 := (revealErr_eq {u | u % 2 = 1} 0).2 (by simp)
  have b1 := (revealErr_eq {u | u % 2 = 1} 1).1 (by simp)
  have b2 := (revealErr_eq {u | u % 2 = 1} 2).2 (by simp)
  have b3 := (revealErr_eq {u | u % 2 = 1} 3).1 (by simp)
  have key : ∀ {B B' : Set ℤ}, CausalLE (revealLaw B) (revealLaw B') → ∀ t, revealErr B' t ≤ revealErr B t := fun h t =>
    err_le_of_causalLE h (IsLowerSet.Iic t) (bit_measurable.comp (measurable_pi_apply t)) (coords_memLp _ t)
  refine ⟨{u | u % 4 = 0}, {u | u % 2 = 1}, ?_, fun h => ?_, fun h => ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [a0, a1, a2, a3, b0, b1, b2, b3]
    norm_num
  · have := key h 0
    rw [a0, b0] at this
    norm_num at this
  · have := key h 1
    rw [a1, b1] at this
    norm_num at this

/-- NC-J10. The worst-phase argument for the open right end has no best-phase counterpart: curves that are non-increasing and continuous in
`θ` at every time, with values in `[0, 1]`, whose infimum over time has the failure set `(-∞, 0]`. -/
theorem ncJ10_best_phase : ∃ Q : ℝ → ℝ → ℝ, (∀ t, Antitone fun θ => Q θ t) ∧ (∀ t, Continuous fun θ => Q θ t) ∧ (∀ θ t, 0 ≤ Q θ t ∧ Q θ t ≤ 1) ∧
    failureSet univ (fun θ => ⨅ t, Q θ t) (1 / 2) = Iic 0 ∧ ¬ IsOpen (Iic (0 : ℝ)) := by
  have hb : ∀ θ t : ℝ, 0 ≤ 1 - min 1 (|t| * max 0 θ) ∧ 1 - min 1 (|t| * max 0 θ) ≤ 1 := fun θ t =>
    ⟨sub_nonneg.2 (min_le_left _ _), sub_le_self _ (le_min zero_le_one (mul_nonneg (abs_nonneg _) (le_max_left _ _)))⟩
  have hbdd : ∀ θ : ℝ, BddBelow (range fun t : ℝ => 1 - min 1 (|t| * max 0 θ)) := fun θ => ⟨0, by rintro _ ⟨t, rfl⟩; exact (hb θ t).1⟩
  refine ⟨fun θ t => 1 - min 1 (|t| * max 0 θ), fun t a b hab => ?_, fun t => by fun_prop, hb, ?_, fun h => ?_⟩
  · exact sub_le_sub_left (min_le_min le_rfl (mul_le_mul_of_nonneg_left (max_le_max le_rfl hab) (abs_nonneg t))) 1
  · ext θ
    simp only [failureSet, mem_ofPred_eq, mem_univ, true_and, mem_Iic]
    constructor
    · intro h
      by_contra hθ
      have hθ' : 0 < θ := not_le.1 hθ
      have h1 := ciInf_le (hbdd θ) θ⁻¹
      have h2 : |θ⁻¹| * max 0 θ = 1 := by rw [max_eq_right hθ'.le, abs_of_pos (inv_pos.2 hθ'), inv_mul_cancel₀ hθ'.ne']
      simp only [h2, min_self, sub_self] at h1
      linarith
    · intro hθ
      simp only [max_eq_left hθ, mul_zero, min_eq_right zero_le_one, sub_zero, ciInf_const]
      norm_num
  · obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 h 0 (mem_Iic.2 le_rfl)
    have : ε / 2 ∈ Iic (0 : ℝ) := hs (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
    linarith [mem_Iic.1 this]

/-! ### The printed latency sweep -/

/-- NC-J11. "On the whole domain" matters. The optimal error of Proposition 7.11 along the latency sweep `d(θ) = θ e^{-θ}`, its formula taken as
printed: non-decreasing up to `θ = 1`, non-increasing from there, and for every tolerance between `σ⋆²` and `P(1/e)` a window. -/
theorem ncJ11_latency {F sig lam : ℝ} (hlam : 0 < lam) (hs : sig < F) :
    MonotoneOn (fun θ => F - Real.exp (-2 * lam * (θ * Real.exp (-θ))) * (F - sig)) (Ioc 0 1) ∧
      AntitoneOn (fun θ => F - Real.exp (-2 * lam * (θ * Real.exp (-θ))) * (F - sig)) (Ici 1) ∧
      ∀ R, sig < R → R < F - Real.exp (-2 * lam * Real.exp (-1)) * (F - sig) →
        HasWindow (Ioi 0) (failureSet (Ioi 0) (fun θ => F - Real.exp (-2 * lam * (θ * Real.exp (-θ))) * (F - sig)) R) := by
  set d : ℝ → ℝ := fun θ => θ * Real.exp (-θ)
  have hd : ∀ θ, HasDerivAt d ((1 - θ) * Real.exp (-θ)) θ := fun θ => by
    have h := (hasDerivAt_id θ).mul ((hasDerivAt_neg θ).exp)
    convert h using 1
    · rfl
    · simp only [id_eq]
      ring
  have hdc : Continuous d := by fun_prop
  -- the error increases with the delay
  have hP : ∀ {x y : ℝ}, x ≤ y → F - Real.exp (-2 * lam * x) * (F - sig) ≤ F - Real.exp (-2 * lam * y) * (F - sig) := fun {x y} hxy => by
    have : Real.exp (-2 * lam * y) ≤ Real.exp (-2 * lam * x) := Real.exp_le_exp.2 (by nlinarith)
    nlinarith
  have hup : MonotoneOn d (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hdc.continuousOn (fun θ _ => (hd θ).differentiableAt.differentiableWithinAt)
    fun θ hθ => by
      rw [interior_Icc] at hθ
      rw [(hd θ).deriv]
      exact mul_nonneg (by linarith [hθ.2]) (Real.exp_pos _).le
  have hdown : AntitoneOn d (Ici 1) := antitoneOn_of_deriv_nonpos (convex_Ici 1) hdc.continuousOn (fun θ _ => (hd θ).differentiableAt.differentiableWithinAt)
    fun θ hθ => by
      rw [interior_Ici] at hθ
      rw [(hd θ).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [mem_Ioi.1 hθ]) (Real.exp_pos _).le
  refine ⟨fun a ha b hb hab => hP (hup ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩ hab), fun a ha b hb hab => hP (hdown ha hb hab), fun R h1 h2 => ?_⟩
  have hF : Continuous fun x : ℝ => F - Real.exp (-2 * lam * x) * (F - sig) := by fun_prop
  have h0 : (fun x : ℝ => F - Real.exp (-2 * lam * x) * (F - sig)) 0 = sig := by simp
  have ht0 : Tendsto d (𝓝[>] 0) (𝓝 0) := by
    have := hdc.tendsto 0
    simp only [d, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hti : Tendsto d atTop (𝓝 0) := by simpa [d] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hlow : ∀ {l : Filter ℝ}, Tendsto d l (𝓝 0) → ∀ᶠ θ in l, F - Real.exp (-2 * lam * d θ) * (F - sig) < R := fun hl => by
    have := (hF.tendsto 0).comp hl
    rw [show F - Real.exp (-2 * lam * 0) * (F - sig) = sig from h0] at this
    exact this.eventually (gt_mem_nhds h1)
  have hn1 : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  have hn0 : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨u, hu, hu1, hu0⟩ := ((hlow ht0).and (hn1.and hn0)).exists
  obtain ⟨v, hv, hv1⟩ := ((hlow hti).and (eventually_gt_atTop 1)).exists
  refine ⟨1, ⟨mem_Ioi.2 one_pos, by simpa using h2⟩, ⟨u, hu0, fun h => absurd h.2 (not_lt.2 (le_of_lt hu)), hu1⟩, v, mem_Ioi.2 (by linarith),
    fun h => absurd h.2 (not_lt.2 (le_of_lt hv)), hv1⟩

/-- PC-J. A strict instance for every signal with positive variance: a causally ordered sweep on `(0, 1)` with strictly decreasing continuous
error, whose failure set at the tolerance `(1 - x)·Var` is `(0, x)`. -/
theorem pcJ_strict (ρ : Measure (ℝ → ℝ)) [hρ : IsProbabilityMeasure ρ] (hZ : ∀ t, MemLp (fun x : ℝ → ℝ => x t) 2 ρ) (t : ℝ)
    (hv : 0 < ∫ x, (x t - ∫ y, y t ∂ρ) ^ 2 ∂ρ) :
    ∃ L : ℝ → Measure ((ℝ → ℝ) × (ℝ → Bool × ℝ)), (∀ θ₁ ∈ Ioo (0 : ℝ) 1, ∀ θ₂ ∈ Ioo (0 : ℝ) 1, θ₁ < θ₂ → CausalLE (L θ₁) (L θ₂)) ∧
      ContinuousOn (fun θ => phaseErr (L θ) (fun t => Iic t) t) (Ioo 0 1) ∧ StrictAntiOn (fun θ => phaseErr (L θ) (fun t => Iic t) t) (Ioo 0 1) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, failureSet (Ioo 0 1) (fun θ => phaseErr (L θ) (fun t => Iic t) t) ((1 - x) * ∫ x, (x t - ∫ y, y t ∂ρ) ^ 2 ∂ρ) = Ioo 0 x := by
  set v := ∫ x, (x t - ∫ y, y t ∂ρ) ^ 2 ∂ρ
  obtain ⟨L, -, hord, herr⟩ := realisation ρ hZ (D := Ioo (0 : ℝ) 1) (p := fun θ => 1 - θ) (fun a _ b _ h => sub_le_sub_left h 1)
    fun θ hθ => ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have e : ∀ θ ∈ Ioo (0 : ℝ) 1, phaseErr (L θ) (fun t => Iic t) t = (1 - θ) * v := fun θ hθ => herr θ hθ t
  refine ⟨L, hord, ContinuousOn.congr (by fun_prop) e, fun a ha b hb hab => ?_, fun x hx => ?_⟩
  · simp only [e a ha, e b hb]
    exact mul_lt_mul_of_pos_right (by linarith) hv
  · ext θ
    constructor
    · rintro ⟨hθ, h⟩
      simp only [e θ hθ] at h
      exact ⟨hθ.1, by linarith [lt_of_mul_lt_mul_right h hv.le]⟩
    · intro hθ
      have hD : θ ∈ Ioo (0 : ℝ) 1 := ⟨hθ.1, hθ.2.trans hx.2⟩
      refine ⟨hD, ?_⟩
      simp only [e θ hD]
      exact mul_lt_mul_of_pos_right (by linarith [hθ.2]) hv

end RLT.KF006
