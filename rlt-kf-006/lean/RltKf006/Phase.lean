/-
RLT-KF-006, part 4: errors that depend on the time (question 3). Fixed time, worst phase, best phase, averages over a fixed window and
over each sweep's own period; what each of them needs.
-/
import RltKf006.Order

namespace RLT.KF006

open MeasureTheory ProbabilityTheory Set Filter Topology

section Periodic
variable {J O : Type} [iO : MeasurableSpace O] {L : Measure ((ℝ → ℝ) × (J → O))} [hprob : IsProbabilityMeasure L] {A : ℝ → Set J}

/-- KJ-C1, first half. For a cyclostationary pair the error is periodic in time. -/
theorem phaseErr_periodic {T : ℝ} (hL : Cyclostationary L A T) (hZ : ∀ t, MemLp (fun p : (ℝ → ℝ) × (J → O) => p.1 t) 1 L) :
    Function.Periodic (phaseErr L A) T := by
  intro t
  obtain ⟨σ, hσ, hmap⟩ := hL
  set φ : (ℝ → ℝ) × (J → O) → (ℝ → ℝ) × (J → O) := fun p => (fun u => p.1 (u + T), fun j => p.2 (σ j))
  have hφ : Measurable φ := by
    refine Measurable.prodMk (Measurable.of_eval fun u => ?_) (Measurable.of_eval fun j => ?_)
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd
  have hm : KF003.obsField (fun u (p : (ℝ → ℝ) × (J → O)) => p.2 u) (A t) ≤ Prod.instMeasurableSpace :=
    iSup₂_le fun u _ => ((measurable_pi_apply u).comp measurable_snd).comap_le
  have h := KF003.mse_comp_map (μ := L) (g := fun p : (ℝ → ℝ) × (J → O) => p.1 t) hm hφ (by rw [hmap]; exact memLp_one_iff_integrable.1 (hZ t))
  rw [hmap] at h
  have hc : (KF003.obsField (fun u (p : (ℝ → ℝ) × (J → O)) => p.2 u) (A t)).comap φ = KF003.obsField (fun u (p : (ℝ → ℝ) × (J → O)) => p.2 u) (A (t + T)) := by
    rw [← hσ t, KF003.obsField, KF003.obsField, iSup_image, MeasurableSpace.comap_iSup]
    refine iSup_congr fun j => ?_
    rw [MeasurableSpace.comap_iSup]
    exact iSup_congr fun _ => MeasurableSpace.comap_comp
  rw [hc] at h
  exact h

/-- KJ-C1, second half. For a stationary pair, cyclostationary with every period, the error has one value: the printed `P(θ)`. -/
theorem phaseErr_const (hL : ∀ T, Cyclostationary L A T) (hZ : ∀ t, MemLp (fun p : (ℝ → ℝ) × (J → O) => p.1 t) 1 L) (t : ℝ) :
    phaseErr L A t = phaseErr L A 0 := by
  have := phaseErr_periodic (hL t) hZ 0
  rwa [zero_add] at this

end Periodic

section Metrics
variable {D : Set ℝ} {Q : ℝ → ℝ → ℝ}

/-- KJ-C3. The worst phase. From the pointwise order and a bound: the supremum is non-increasing, and its failure sets are the unions of
the pointwise ones. Continuity in `θ` at each fixed time is enough for an open right end. -/
theorem worst_phase (hQ : ∀ t, AntitoneOn (fun θ => Q θ t) D) (hb : ∀ θ ∈ D, BddAbove (range (Q θ))) :
    AntitoneOn (fun θ => ⨆ t, Q θ t) D ∧ (∀ R, failureSet D (fun θ => ⨆ t, Q θ t) R = ⋃ t, failureSet D (fun θ => Q θ t) R) ∧
      (∀ R, LowerClass D (failureSet D (fun θ => ⨆ t, Q θ t) R)) ∧
      (D.OrdConnected → (∀ t, ContinuousOn (fun θ => Q θ t) D) → ∀ R, failureSet D (fun θ => ⨆ t, Q θ t) R = ∅ ∨
        failureSet D (fun θ => ⨆ t, Q θ t) R = D ∨ ∃ x ∈ D, failureSet D (fun θ => ⨆ t, Q θ t) R = D ∩ Iio x) := by
  have hP : AntitoneOn (fun θ => ⨆ t, Q θ t) D := fun θ₁ h₁ θ₂ h₂ hle => ciSup_mono (hb θ₁ h₁) fun t => hQ t h₁ h₂ hle
  have hU : ∀ R, failureSet D (fun θ => ⨆ t, Q θ t) R = ⋃ t, failureSet D (fun θ => Q θ t) R := fun R => by
    ext θ
    simp only [failureSet, mem_ofPred_eq, mem_iUnion, exists_and_left]
    refine and_congr_right fun hθ => ⟨fun h => exists_lt_of_lt_ciSup h, fun ⟨t, h⟩ => h.trans_le (le_ciSup (hb θ hθ) t)⟩
  refine ⟨hP, hU, class_of_antitone hP, fun hD hc R => ?_⟩
  -- each pointwise failure set is relatively open
  have hopen : ∀ t, ∃ U, IsOpen U ∧ failureSet D (fun θ => Q θ t) R = D ∩ U := fun t => by
    obtain ⟨U, hUo, e⟩ := continuousOn_iff'.1 (hc t) (Ioi R) isOpen_Ioi
    refine ⟨U, hUo, ?_⟩
    rw [inter_comm D U, ← e]
    ext θ
    exact and_comm
  choose U hUo e using hopen
  refine trichotomy_open hD (fun θ h => h.1) (fun θ hθ η hη hle => initial_segment hP R hθ hη hle) (isOpen_iUnion hUo) ?_
  rw [hU, inter_iUnion]
  exact iUnion_congr e

/-- KJ-C4. The best phase is non-increasing too. -/
theorem best_phase (hQ : ∀ t, AntitoneOn (fun θ => Q θ t) D) (hb : ∀ θ ∈ D, BddBelow (range (Q θ))) :
    AntitoneOn (fun θ => ⨅ t, Q θ t) D ∧ ∀ R, LowerClass D (failureSet D (fun θ => ⨅ t, Q θ t) R) := by
  have hP : AntitoneOn (fun θ => ⨅ t, Q θ t) D := fun θ₁ h₁ θ₂ h₂ hle => ciInf_mono (hb θ₂ h₂) fun t => hQ t h₁ h₂ hle
  exact ⟨hP, class_of_antitone hP⟩

/-- KJ-C5. The average over one time window, the same for all `θ`. -/
theorem window_average (hQ : ∀ t, AntitoneOn (fun θ => Q θ t) D) {a b : ℝ} (hab : a ≤ b) (hi : ∀ θ ∈ D, IntervalIntegrable (Q θ) volume a b) :
    AntitoneOn (fun θ => ∫ t in a..b, Q θ t) D :=
  fun θ₁ h₁ θ₂ h₂ hle => intervalIntegral.integral_mono_on hab (hi θ₂ h₂) (hi θ₁ h₁) fun t _ => hQ t h₁ h₂ hle

/-- KJ-C7, the comparison behind it. Two periodic curves, one below the other at every time, have ordered averages, each over its own
period; the periods need no relation. -/
theorem average_le_of_periodic {f g : ℝ → ℝ} {S T : ℝ} (hS : 0 < S) (hT : 0 < T) (hf : Function.Periodic f S) (hg : Function.Periodic g T)
    (fi : ∀ a b, IntervalIntegrable f volume a b) (gi : ∀ a b, IntervalIntegrable g volume a b) (hg0 : ∀ t, 0 ≤ g t) (hle : ∀ t, f t ≤ g t) :
    average S f ≤ average T g := by
  set a := ∫ t in (0 : ℝ)..S, f t
  set b := ∫ t in (0 : ℝ)..T, g t
  have hb : 0 ≤ b := intervalIntegral.integral_nonneg hT.le fun t _ => hg0 t
  set C := sSup ((fun t => ∫ x in (0 : ℝ)..t, g x) '' Icc 0 T)
  -- `N` periods of `f` against whole periods of `g`
  have key : ∀ N : ℕ, (N : ℝ) * (a - S * (T⁻¹ * b)) ≤ C := fun N => by
    have h1 : ∫ t in (0 : ℝ)..N * S, f t = N * a := by
      have := hf.intervalIntegral_add_zsmul_eq (n := (N : ℤ)) (t := 0) fi
      simpa using this
    have h2 := hg.integral_le_sSup_add_zsmul_of_pos (gi 0 T) hT (N * S)
    have h3 : ∫ t in (0 : ℝ)..N * S, f t ≤ ∫ t in (0 : ℝ)..N * S, g t :=
      intervalIntegral.integral_mono_on (by positivity) (fi _ _) (gi _ _) fun t _ => hle t
    have h4 : (⌊N * S / T⌋ : ℝ) * b ≤ N * S / T * b := mul_le_mul_of_nonneg_right (Int.floor_le _) hb
    rw [zsmul_eq_mul] at h2
    have h5 : (N : ℝ) * S / T * b = N * (S * (T⁻¹ * b)) := by ring
    rw [h1] at h3
    change _ ≤ C + _ at h2
    linarith
  have hfin : a - S * (T⁻¹ * b) ≤ 0 := by
    by_contra hcon
    obtain ⟨N, hN⟩ := exists_nat_gt (C / (a - S * (T⁻¹ * b)))
    exact absurd (key N) (not_le.2 ((div_lt_iff₀ (not_le.1 hcon)).1 hN))
  change S⁻¹ * a ≤ T⁻¹ * b
  rw [inv_mul_le_iff₀ hS]
  linarith

/-- KJ-C7. The average over the sweep's own period, which may depend on `θ`. -/
theorem own_period_average {T : ℝ → ℝ} (hQ : ∀ t, AntitoneOn (fun θ => Q θ t) D) (hT : ∀ θ ∈ D, 0 < T θ)
    (hp : ∀ θ ∈ D, Function.Periodic (Q θ) (T θ)) (hi : ∀ θ ∈ D, ∀ a b, IntervalIntegrable (Q θ) volume a b) (h0 : ∀ θ ∈ D, ∀ t, 0 ≤ Q θ t) :
    AntitoneOn (fun θ => average (T θ) (Q θ)) D ∧ ∀ R, LowerClass D (failureSet D (fun θ => average (T θ) (Q θ)) R) := by
  have hP : AntitoneOn (fun θ => average (T θ) (Q θ)) D := fun θ₁ h₁ θ₂ h₂ hle =>
    average_le_of_periodic (hT θ₂ h₂) (hT θ₁ h₁) (hp θ₂ h₂) (hp θ₁ h₁) (hi θ₂ h₂) (hi θ₁ h₁) (h0 θ₁ h₁) fun t => hQ t h₁ h₂ hle
  exact ⟨hP, class_of_antitone hP⟩

/-- KJ-C8. The average is continuous in `θ` when the curve, read at almost every fixed fraction of the period, is. -/
theorem average_continuous {T : ℝ → ℝ} {C : ℝ} (hT : ∀ θ ∈ D, 0 < T θ) (hm : ∀ θ ∈ D, Measurable (Q θ)) (hC : ∀ θ ∈ D, ∀ t, |Q θ t| ≤ C)
    (hc : ∀ x ∈ D, ∀ᵐ φ : ℝ, ContinuousWithinAt (fun θ => Q θ (φ * T θ)) D x) : ContinuousOn (fun θ => average (T θ) (Q θ)) D := by
  have e : ∀ θ ∈ D, average (T θ) (Q θ) = ∫ φ in (0 : ℝ)..1, Q θ (φ * T θ) := fun θ hθ => by
    rw [intervalIntegral.integral_comp_mul_right (fun t => Q θ t) (hT θ hθ).ne']
    simp [average]
  refine ContinuousOn.congr (fun x hx => ?_) e
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => C) ?_ ?_ intervalIntegrable_const ?_
  · exact eventually_mem_nhdsWithin.mono fun θ hθ => ((hm θ hθ).comp (by fun_prop)).aestronglyMeasurable
  · exact eventually_mem_nhdsWithin.mono fun θ hθ => Eventually.of_forall fun φ _ => hC θ hθ _
  · exact (hc x hx).mono fun φ h _ => h

end Metrics

section Measurability

/-- Minkowski's inequality for the second moment. -/
theorem sqrt_integral_add_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    √(∫ ω, (f ω + g ω) ^ 2 ∂μ) ≤ √(∫ ω, f ω ^ 2 ∂μ) + √(∫ ω, g ω ^ 2 ∂μ) := by
  have e : ∀ {k : Ω → ℝ} (hk : MemLp k 2 μ), √(∫ ω, k ω ^ 2 ∂μ) = ‖hk.toLp k‖ := fun {k} hk => by
    have h1 := real_inner_self_eq_norm_sq (hk.toLp k)
    rw [L2.inner_def] at h1
    have h2 : ∫ ω, inner ℝ ((hk.toLp k) ω) ((hk.toLp k) ω) ∂μ = ∫ ω, k ω ^ 2 ∂μ :=
      integral_congr_ae (hk.coeFn_toLp.mono fun ω hω => by simp only [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
    rw [← h2, h1, Real.sqrt_sq (norm_nonneg _)]
  have e2 := e (hf.add hg)
  simp only [Pi.add_apply] at e2
  rw [e2, e hf, e hg, MemLp.toLp_add]
  exact norm_add_le _ _

/-- The root of the error is 1-Lipschitz in the target. -/
theorem sqrt_mse_le {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} [hμ : IsProbabilityMeasure μ] (hm : m ≤ m0) {Z W : Ω → ℝ}
    (hZ : MemLp Z 2 μ) (hW : MemLp W 2 μ) : √(KF003.mse μ m Z) ≤ √(KF003.mse μ m W) + √(∫ ω, (Z ω - W ω) ^ 2 ∂μ) := by
  have hc : MemLp (μ[W|m]) 2 μ := hW.condExp (by norm_num)
  have h1 := KF003.mse_le_of_measurable hm hZ hc stronglyMeasurable_condExp
  have h2 := sqrt_integral_add_le (hW.sub hc) (hZ.sub hW)
  simp only [Pi.sub_apply] at h2
  refine (Real.sqrt_le_sqrt h1).trans (le_trans (le_of_eq ?_) h2)
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)

/-- A function of two times, measurable in the second and continuous in the first on the diagonal, is measurable along the diagonal. -/
theorem measurable_diagonal {g : ℝ → ℝ → ℝ} (hg : ∀ u, Measurable (g u)) (hc : ∀ t, Tendsto (fun u => g u t) (𝓝 t) (𝓝 (g t t))) :
    Measurable fun t => g t t := by
  have hq : ∀ t : ℝ, Tendsto (fun n : ℕ => (⌊((n : ℝ) + 1) * t⌋ : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 t) := fun t => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
    have hn : (0 : ℝ) < n + 1 := by positivity
    have h1 := Int.floor_le (((n : ℝ) + 1) * t)
    have h2 := Int.lt_floor_add_one (((n : ℝ) + 1) * t)
    have e : t - (⌊((n : ℝ) + 1) * t⌋ : ℝ) / ((n : ℝ) + 1) = (((n : ℝ) + 1) * t - ⌊((n : ℝ) + 1) * t⌋) / (n + 1) := by
      rw [sub_div, mul_div_cancel_left₀ _ hn.ne']
    rw [Real.dist_eq, abs_sub_comm, e, abs_of_nonneg (div_nonneg (by linarith) hn.le)]
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) t => g ((⌊((n : ℝ) + 1) * t⌋ : ℝ) / ((n : ℝ) + 1)) t) (fun n => ?_)
    (tendsto_pi_nhds.2 fun t => (hc t).comp (hq t))
  have : Measurable fun p : ℤ × ℝ => g ((p.1 : ℝ) / ((n : ℝ) + 1)) p.2 := measurable_from_prod_countable_right fun k => hg ((k : ℝ) / ((n : ℝ) + 1))
  exact this.comp (f := fun t : ℝ => (⌊((n : ℝ) + 1) * t⌋, t)) ((Int.measurable_floor.comp (measurable_const_mul _)).prodMk measurable_id)

/-- KJ-C6. For a signal that is continuous in mean square, the error is a measurable function of the time. -/
theorem phaseErr_measurable {J O : Type} [iO : MeasurableSpace O] {L : Measure ((ℝ → ℝ) × (J → O))} [hL : IsProbabilityMeasure L] {A : ℝ → Set J}
    (hA : Monotone A) (hZ : ∀ t, MemLp (fun p : (ℝ → ℝ) × (J → O) => p.1 t) 2 L)
    (hc : ∀ t, Tendsto (fun u => ∫ p, (p.1 u - p.1 t) ^ 2 ∂L) (𝓝 t) (𝓝 0)) : Measurable (phaseErr L A) := by
  set F : ℝ → MeasurableSpace ((ℝ → ℝ) × (J → O)) := fun t => KF003.obsField (fun u (p : (ℝ → ℝ) × (J → O)) => p.2 u) (A t)
  have hF : ∀ t, F t ≤ Prod.instMeasurableSpace := fun t => iSup₂_le fun u _ => ((measurable_pi_apply u).comp measurable_snd).comap_le
  -- the root of the error for the target frozen at `u`, the observations running
  set g : ℝ → ℝ → ℝ := fun u t => √(KF003.mse L (F t) fun p => p.1 u)
  have hg : ∀ u, Measurable (g u) := fun u =>
    (show Antitone (g u) from fun a b hab => Real.sqrt_le_sqrt (KF003.mse_antitone (biSup_mono fun j hj => hA hab hj) (hF b) (hZ u))).measurable
  have hroot : Measurable fun t => g t t := measurable_diagonal hg fun t => by
    have h0 : Tendsto (fun u => √(∫ p, (p.1 u - p.1 t) ^ 2 ∂L)) (𝓝 t) (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp (hc t)
      rwa [Real.sqrt_zero] at this
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun u => ?_) h0)
    rw [Real.dist_eq, abs_le]
    have a := sqrt_mse_le (hF t) (hZ u) (hZ t)
    have b := sqrt_mse_le (hF t) (hZ t) (hZ u)
    have e : ∫ p, (p.1 t - p.1 u) ^ 2 ∂L = ∫ p, (p.1 u - p.1 t) ^ 2 ∂L := integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)
    rw [e] at b
    constructor <;> simp only [g] <;> linarith
  have : phaseErr L A = fun t => g t t ^ 2 := funext fun t => (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
  rw [this]
  exact hroot.pow_const 2

end Measurability

/-- KJ-C2 to KJ-C7 together. **Corollary 7.3 for cyclostationary sweeps**: the joint laws are causally ordered on `D`, each is
cyclostationary with its own period, and the signal is continuous in mean square with bounded second moment. Then the error at each fixed
time, the worst phase, the best phase, and the average over each sweep's own period are all non-increasing, with failure sets Empty, All or
a lower ray, and no windows. -/
theorem corollary_7_3_cyclostationary {J : Type} [iJ : Preorder J] {O : ℝ → Type} [iO : ∀ θ, MeasurableSpace (O θ)] {D : Set ℝ}
    {L : ∀ θ, Measure ((ℝ → ℝ) × (J → O θ))} {A : ℝ → Set J} {T : ℝ → ℝ} {C : ℝ}
    (h : ∀ θ₁ ∈ D, ∀ θ₂ ∈ D, θ₁ < θ₂ → CausalLE (L θ₁) (L θ₂)) (hprob : ∀ θ ∈ D, IsProbabilityMeasure (L θ))
    (hA : ∀ t, IsLowerSet (A t)) (hAm : Monotone A) (hT : ∀ θ ∈ D, 0 < T θ) (hL : ∀ θ ∈ D, Cyclostationary (L θ) A (T θ))
    (hZ : ∀ θ ∈ D, ∀ t, MemLp (fun p : (ℝ → ℝ) × (J → O θ) => p.1 t) 2 (L θ)) (hC : ∀ θ ∈ D, ∀ t, ∫ p, p.1 t ^ 2 ∂L θ ≤ C)
    (hc : ∀ θ ∈ D, ∀ t, Tendsto (fun u => ∫ p, (p.1 u - p.1 t) ^ 2 ∂L θ) (𝓝 t) (𝓝 0)) :
    (∀ t, AntitoneOn (fun θ => phaseErr (L θ) A t) D ∧ ∀ R, LowerClass D (failureSet D (fun θ => phaseErr (L θ) A t) R)) ∧
    (AntitoneOn (fun θ => ⨆ t, phaseErr (L θ) A t) D ∧ ∀ R, LowerClass D (failureSet D (fun θ => ⨆ t, phaseErr (L θ) A t) R)) ∧
    (AntitoneOn (fun θ => ⨅ t, phaseErr (L θ) A t) D ∧ ∀ R, LowerClass D (failureSet D (fun θ => ⨅ t, phaseErr (L θ) A t) R)) ∧
    (AntitoneOn (fun θ => average (T θ) (phaseErr (L θ) A)) D ∧ ∀ R, LowerClass D (failureSet D (fun θ => average (T θ) (phaseErr (L θ) A)) R)) := by
  have hQ : ∀ t, AntitoneOn (fun θ => phaseErr (L θ) A t) D := fun t =>
    sweep_antitone h (hA t) (measurable_pi_apply t) fun θ hθ => hZ θ hθ t
  have hb : ∀ θ ∈ D, ∀ t, 0 ≤ phaseErr (L θ) A t ∧ phaseErr (L θ) A t ≤ C := fun θ hθ t => by
    have := hprob θ hθ
    have := err_bounds (z := fun x : ℝ → ℝ => x t) (hZ θ hθ t) (A t)
    exact ⟨this.1, this.2.trans (hC θ hθ t)⟩
  have hi : ∀ θ ∈ D, ∀ a b, IntervalIntegrable (phaseErr (L θ) A) volume a b := fun θ hθ a b => by
    have := hprob θ hθ
    refine (intervalIntegrable_const (c := C)).mono_fun (phaseErr_measurable hAm (hZ θ hθ) (hc θ hθ)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    simp only
    rw [Real.norm_of_nonneg (hb θ hθ t).1]
    exact (hb θ hθ t).2.trans (le_abs_self C)
  have hw := worst_phase hQ fun θ hθ => ⟨C, by rintro _ ⟨t, rfl⟩; exact (hb θ hθ t).2⟩
  refine ⟨fun t => ⟨hQ t, class_of_antitone (hQ t)⟩, ⟨hw.1, hw.2.2.1⟩, best_phase hQ fun θ hθ => ⟨0, by rintro _ ⟨t, rfl⟩; exact (hb θ hθ t).1⟩,
    own_period_average hQ hT (fun θ hθ => ?_) hi fun θ hθ t => (hb θ hθ t).1⟩
  have := hprob θ hθ
  exact phaseErr_periodic (hL θ hθ) fun t => (hZ θ hθ t).mono_exponent one_le_two

end RLT.KF006
