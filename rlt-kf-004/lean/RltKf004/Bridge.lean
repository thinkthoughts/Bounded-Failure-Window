/-
RLT-KF-004, part 9: process-level links to the accepted 001D model (KE-B1, KE-B2).
-/
import RltKf004.Signal

namespace RLT.KF004

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

section White

theorem one_sub_cos_le (t ω : ℝ) : (1 - Real.cos (t * ω)) * (1 + ω ^ 2) ≤ (t ^ 2 + 2) * ω ^ 2 := by
  have h1 : 1 - Real.cos (t * ω) ≤ (t * ω) ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := t * ω)]
  have h2 : 1 - Real.cos (t * ω) ≤ 2 := by linarith [Real.neg_one_le_cos (t * ω)]
  nlinarith [sq_nonneg ω, mul_le_mul_of_nonneg_right h2 (sq_nonneg ω), sq_nonneg (t * ω)]

theorem integrable_one_sub_cos (t : ℝ) : Integrable fun ω : ℝ => (1 - Real.cos (t * ω)) / ω ^ 2 := by
  refine (integrable_inv_one_add_sq.const_mul (t ^ 2 + 2)).mono' (by fun_prop : Measurable _).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (div_nonneg (by linarith [Real.cos_le_one (t * ω)]) (sq_nonneg _)), ← div_eq_mul_inv]
  rcases eq_or_ne ω 0 with h | h
  · subst h; simp; positivity
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact one_sub_cos_le t ω

/-- `∫ (1 - cos tω)/ω² dω = π|t|`, obtained from the Ornstein-Uhlenbeck transform as `λ → 0`. -/
theorem integral_one_sub_cos (t : ℝ) : ∫ ω : ℝ, (1 - Real.cos (t * ω)) / ω ^ 2 = Real.pi * |t| := by
  set l : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hl : ∀ n, 0 < l n := fun n => by positivity
  have hl0 : Tendsto l atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : ∀ n, ∫ ω : ℝ, (1 - Real.cos (t * ω)) / (l n ^ 2 + ω ^ 2) = Real.pi * ((1 - Real.exp (-l n * |t|)) / l n) := fun n => by
    have hd := ouDens_signal (hl n) one_pos.le
    have := isFiniteMeasure_spec hd
    have e0 := ou_transform (hl n) one_pos.le 0
    have e1 := ou_transform (hl n) one_pos.le t
    simp only [zero_mul, Real.cos_zero, abs_zero, mul_zero, Real.exp_zero, mul_one] at e0
    have e2 := integral_sub (integrable_const (μ := spec (ouDens (l n) 1)) (1 : ℝ)) ((memLp_cos (spec (ouDens (l n) 1)) t).integrable one_le_two)
    rw [e0, e1, integral_spec hd.meas hd.nonneg] at e2
    have e3 : ∫ ω : ℝ, (1 - Real.cos (t * ω)) / (l n ^ 2 + ω ^ 2)
        = Real.pi * ∫ ω : ℝ, ouDens (l n) 1 ω / (2 * Real.pi) * (1 - Real.cos (t * ω)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [ouDens]
      have := Real.pi_ne_zero
      field_simp
    rw [e3, e2]
    ring
  have h2 : Tendsto (fun n => ∫ ω : ℝ, (1 - Real.cos (t * ω)) / (l n ^ 2 + ω ^ 2)) atTop (𝓝 (∫ ω : ℝ, (1 - Real.cos (t * ω)) / ω ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => (1 - Real.cos (t * ω)) / ω ^ 2)
      (fun n => (by fun_prop : Measurable fun ω : ℝ => (1 - Real.cos (t * ω)) / (l n ^ 2 + ω ^ 2)).aestronglyMeasurable) (integrable_one_sub_cos t) ?_ ?_
    · intro n
      have h0 : ∀ᵐ ω : ℝ, ω ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [h0] with ω hω
      have hc : 0 ≤ 1 - Real.cos (t * ω) := by linarith [Real.cos_le_one (t * ω)]
      rw [Real.norm_of_nonneg (div_nonneg hc (by positivity))]
      exact div_le_div_of_nonneg_left hc (by positivity) (by linarith [sq_nonneg (l n)])
    · have h0 : ∀ᵐ ω : ℝ, ω ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [h0] with ω hω
      have : Tendsto (fun n => l n ^ 2 + ω ^ 2) atTop (𝓝 (0 ^ 2 + ω ^ 2)) := (hl0.pow 2).add_const _
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at this
      exact tendsto_const_nhds.div this (by positivity)
  have h3 : Tendsto (fun n => Real.pi * ((1 - Real.exp (-l n * |t|)) / l n)) atTop (𝓝 (Real.pi * |t|)) := by
    refine Tendsto.const_mul _ ?_
    have hd : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x * |t|)) |t| 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).neg.mul_const |t|).exp).const_sub 1
      simpa using h
    have := hd.tendsto_slope_zero_right.comp (tendsto_nhdsWithin_iff.2 ⟨hl0, Eventually.of_forall fun n => hl n⟩)
    refine this.congr fun n => ?_
    simp [div_eq_inv_mul]
  exact tendsto_nhds_unique h2 (h3.congr fun n => (h1 n).symm)

/-- Covariances of white noise of density `c` integrated over two intervals: `c` times their signed overlap. -/
theorem white_cov {c : ℝ} (hc : 0 ≤ c) (I J : Span) :
    ∫ ω, (spanCos I ω * spanCos J ω + spanSin I ω * spanSin J ω) ∂spec (fun _ => c)
      = c / 2 * (|I.right - J.left| + |I.left - J.right| - |I.right - J.right| - |I.left - J.left|) := by
  rw [integral_spec measurable_const fun _ => hc]
  set q : ℝ → ℝ → ℝ := fun t ω => (1 - Real.cos (t * ω)) / ω ^ 2
  have hq : ∀ t, Integrable (q t) := integrable_one_sub_cos
  have h0 : ∀ᵐ ω : ℝ, ω ≠ 0 := by simp [ae_iff, measure_singleton]
  have e : (fun ω => c / (2 * Real.pi) * (spanCos I ω * spanCos J ω + spanSin I ω * spanSin J ω)) =ᵐ[volume]
      fun ω => c / (2 * Real.pi) * (((q (I.right - J.left) ω + q (I.left - J.right) ω) - q (I.right - J.right) ω) - q (I.left - J.left) ω) := by
    filter_upwards [h0] with ω hω
    have a1 := mul_spanCos I ω
    have a2 := mul_spanCos J ω
    have a3 := mul_spanSin I ω
    have a4 := mul_spanSin J ω
    have e1 : spanCos I ω * spanCos J ω + spanSin I ω * spanSin J ω
        = ((ω * spanCos I ω) * (ω * spanCos J ω) + (ω * spanSin I ω) * (ω * spanSin J ω)) / ω ^ 2 := by field_simp
    rw [e1, a1, a2, a3, a4]
    simp only [q, sub_mul, Real.cos_sub]
    ring
  have b1 := integral_sub (((hq (I.right - J.left)).add (hq (I.left - J.right))).sub (hq (I.right - J.right))) (hq (I.left - J.left))
  have b2 := integral_sub ((hq (I.right - J.left)).add (hq (I.left - J.right))) (hq (I.right - J.right))
  have b3 := integral_add (hq (I.right - J.left)) (hq (I.left - J.right))
  simp only [Pi.add_apply, Pi.sub_apply] at b1 b2 b3
  rw [integral_congr_ae e, integral_const_mul, b1, b2, b3]
  simp only [q, integral_one_sub_cos]
  field_simp

/-- KE-B2. The increments of `Π^{-1/2}` times a Brownian motion, for intervals in `[0, ∞)`, form a Gaussian family with the covariances
of a noise of constant density `1/Π`. -/
theorem brownian_is_white {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {p : ℝ} (hp : 0 < p) :
    IsGaussianProcess (fun (I : ℝ≥0 × ℝ≥0) ω => (√p)⁻¹ * (W I.2 ω - W I.1 ω)) P ∧
      ∀ a b c d : ℝ≥0, ∫ ω, ((√p)⁻¹ * (W b ω - W a ω)) * ((√p)⁻¹ * (W d ω - W c ω)) ∂P
        = ∫ ω, (spanCos ⟨a, b⟩ ω * spanCos ⟨c, d⟩ ω + spanSin ⟨a, b⟩ ω * spanSin ⟨c, d⟩ ω) ∂spec fun _ω => 1 / p := by
  have hG := hW.toIsPreBrownianReal.isGaussianProcess
  have h0 : ∀ t, ∫ ω, W t ω ∂P = 0 := hW.toIsPreBrownianReal.integral_eval
  have hL := memLp_of_gaussian hG
  constructor
  · refine gaussian_of_near hG h0 fun I => near_of_orth hL (((hL I.2).sub (hL I.1)).const_mul _) fun A hA h => ?_
    have e := integral_sub (hA.integrable_mul (hL I.2)) (hA.integrable_mul (hL I.1))
    simp only [Pi.mul_apply, h, sub_zero] at e
    have e2 : ∀ ω, A ω * ((√p)⁻¹ * (W I.2 ω - W I.1 ω)) = (√p)⁻¹ * (A ω * W I.2 ω - A ω * W I.1 ω) := fun ω => by ring
    simp only [e2, integral_const_mul, e, mul_zero]
  · intro a b c d
    have hsq : (√p)⁻¹ * (√p)⁻¹ = 1 / p := by rw [← mul_inv, Real.mul_self_sqrt hp.le, one_div]
    have hcov := KF001D.brownian_cov hW.toIsPreBrownianReal
    have i := fun s t => (hL s).integrable_mul (hL t)
    have a1 := integral_sub (((i b d).add (i a c)).sub (i b c)) (i a d)
    have a2 := integral_sub ((i b d).add (i a c)) (i b c)
    have a3 := integral_add (i b d) (i a c)
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply] at a1 a2 a3
    have e : ∀ ω, ((√p)⁻¹ * (W b ω - W a ω)) * ((√p)⁻¹ * (W d ω - W c ω))
        = 1 / p * (W b ω * W d ω + W a ω * W c ω - W b ω * W c ω - W a ω * W d ω) := fun ω => by rw [← hsq]; ring
    simp only [e, integral_const_mul]
    rw [a1, a2, a3, hcov, hcov, hcov, hcov, white_cov (by positivity)]
    have m : ∀ x y : ℝ≥0, ((min x y : ℝ≥0) : ℝ) = (x + y - |(x : ℝ) - y|) / 2 := fun x y => by
      rw [NNReal.coe_min]
      rcases le_total (x : ℝ) y with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    simp only [m]
    ring

end White

section Hidden
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {lam Sig : ℝ} {W x : ℝ≥0 → Ω → ℝ} {x₀ : Ω → ℝ}

/-- The hidden state of 001D started in its stationary law: two-time covariance. -/
theorem hidden_cov (hW : IsBrownianReal W P) (hl : 0 < lam) (hS : 0 ≤ Sig) (h0 : AEMeasurable x₀ P)
    (hlaw : P.map x₀ = gaussianReal 0 (Sig / lam).toNNReal) (hi : IndepFun x₀ (fun ω t => W t ω) P)
    (hx : ∀ᵐ ω ∂P, KF001D.IsSol lam (x₀ ω) (fun t => √(2 * Sig) * W t ω) (fun t => x t ω)) :
    IsGaussianProcess x P ∧ (∀ t, ∫ ω, x t ω ∂P = 0) ∧ ∀ t r, ∫ ω, x t ω * x r ω ∂P = Sig / lam * Real.exp (-lam * |(t : ℝ) - r|) := by
  have hWp := hW.toIsPreBrownianReal
  have := hWp.isGaussianProcess.isProbabilityMeasure
  have hσ : √(2 * Sig) * √(2 * Sig) = 2 * Sig := Real.mul_self_sqrt (by positivity)
  set M : ℝ≥0 → Ω → ℝ := fun t ω => √(2 * Sig) * W t ω
  have hWL := KF001D.brownian_memLp hWp
  have hML : ∀ t, MemLp (M t) 2 P := fun t => (hWL t).const_mul _
  have hMcov : ∀ s t, ∫ ω, M s ω * M t ω ∂P = 2 * Sig * (min s t : ℝ≥0) := fun s t => by
    rw [← KF001D.brownian_cov hWp, ← integral_const_mul, ← hσ]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [M]; ring)
  have hMmean : ∀ t, ∫ ω, M t ω ∂P = 0 := fun t => by simp only [M]; rw [integral_const_mul, hWp.integral_eval, mul_zero]
  have hD : KF001D.Driving (2 * Sig) M P := ⟨hML, hMmean, hMcov, hW.cont.mono fun ω hω => continuous_const.mul hω⟩
  have hMG : IsGaussianProcess M P := hWp.isGaussianProcess.smul fun _ => √(2 * Sig)
  have hx0L : MemLp x₀ 2 P := by
    have : HasLaw x₀ (gaussianReal 0 (Sig / lam).toNNReal) P := ⟨h0, hlaw⟩
    exact this.hasGaussianLaw.memLp_two
  have hx0G : IsGaussianProcess (fun (_ : Unit) => x₀) P := isGaussianProcess_of_comb (fun _ => h0) fun c => by
    have e : comb (fun _ : Unit => x₀) c = (fun y => c () * y) ∘ x₀ := by
      funext ω
      exact (Finsupp.sum_fintype c (fun _ r => r * x₀ ω) (fun _ => zero_mul _)).trans (by simp)
    have e2 : P.map (comb (fun _ : Unit => x₀) c) = (gaussianReal 0 (Sig / lam).toNNReal).map fun y => c () * y := by
      rw [e, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) h0, hlaw]
    exact ⟨_, _, e2.trans (gaussianReal_map_const_mul _)⟩
  have hx0m : ∫ ω, x₀ ω ∂P = 0 := by
    have h := integral_map h0 (f := fun y : ℝ => y) (by fun_prop)
    rw [← h, hlaw, integral_id_gaussianReal]
  have hiM : IndepFun (KF003.path fun _ : Unit => x₀) (KF003.path M) P :=
    hi.comp (φ := fun y (_ : Unit) => y) (ψ := fun (f : ℝ≥0 → ℝ) t => √(2 * Sig) * f t) (by fun_prop) (by fun_prop)
  have G := gaussian_sumElim hx0G hMG (fun _ => hx0m) hMmean hiM
  have G0 : ∀ i, ∫ ω, Sum.elim (fun _ : Unit => x₀) M i ω ∂P = 0 := by rintro (_ | t); exacts [hx0m, hMmean t]
  have L := memLp_of_gaussian G
  have hmild := KF001D.ae_eq_mild hD hx
  have hxL : ∀ t, MemLp (x t) 2 P := fun t =>
    MemLp.ae_eq (hmild t).symm ((hx0L.const_mul _).add (KF001D.memLp_noisePart hD t))
  -- correlations with the state at time `t` only involve the initial value and the noise up to `t`
  have hcausal : ∀ (t : ℝ≥0) {A : Ω → ℝ}, MemLp A 2 P → ∫ ω, A ω * x₀ ω ∂P = 0 → (∀ u ≤ t, ∫ ω, A ω * M u ω ∂P = 0) →
      ∫ ω, A ω * x t ω ∂P = 0 := by
    intro t A hA hA0 hAM
    have e1 : ∫ ω, A ω * x t ω ∂P = ∫ ω, (Real.exp (-lam * t) * (A ω * x₀ ω) + A ω * KF001D.noisePart lam (fun u => M u ω) t) ∂P :=
      integral_congr_ae ((hmild t).mono fun ω hω => by simp only [hω]; ring)
    have e2 := KF001D.integral_mul_noisePart (a := lam) hD t hA
    have e3 : ∫ u in (0 : ℝ)..t, Real.exp (-lam * (t - u)) * ∫ ω, A ω * M u.toNNReal ω ∂P = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => by
        rw [uIcc_of_le t.coe_nonneg] at hu
        simp only
        rw [hAM _ (Real.toNNReal_le_iff_le_coe.2 hu.2), mul_zero]]
      simp
    rw [hAM t le_rfl, e3, mul_zero, sub_zero] at e2
    have e4 := integral_add ((hA.integrable_mul hx0L).const_mul (Real.exp (-lam * t))) (hA.integrable_mul (KF001D.memLp_noisePart (a := lam) hD t))
    simp only [Pi.mul_apply] at e4
    rw [e1, e4, integral_const_mul, hA0, e2]
    simp
  have hnear : ∀ t, Near P (Sum.elim (fun _ : Unit => x₀) M) (x t) := fun t => near_of_orth L (hxL t) fun A hA h =>
    hcausal t hA (h (Sum.inl ())) fun u _ => h (Sum.inr u)
  have hvar : ∀ t, ∫ ω, x t ω * x t ω ∂P = Sig / lam := by
    intro t
    have hs := KF001D.stationary_exists hD hMG hl (by positivity) h0
      (hi.comp (φ := id) (ψ := fun (f : ℝ≥0 → ℝ) t => √(2 * Sig) * f t) measurable_id (by fun_prop)) hx
      (by rw [hlaw]; congr 2; field_simp) t
    have hm := (hxL t).aestronglyMeasurable.aemeasurable
    have h1 := integral_map hm (f := fun y : ℝ => y * y) (by fun_prop)
    rw [← h1, hs, hlaw]
    have h2 := variance_id_gaussianReal (μ := 0) (v := (Sig / lam).toNNReal)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h2
    rw [Real.coe_toNNReal _ (by positivity)] at h2
    simpa [pow_two] using h2
  -- the state restarted at time `r`
  have hstep : ∀ r h : ℝ≥0, ∫ ω, x r ω * x (r + h) ω ∂P = Sig / lam * Real.exp (-lam * h) := by
    intro r h
    set M' : ℝ≥0 → Ω → ℝ := fun u ω => M (r + u) ω - M r ω
    have hM'L : ∀ u, MemLp (M' u) 2 P := fun u => (hML _).sub (hML _)
    have hM'c : ∀ {A : Ω → ℝ} (_ : MemLp A 2 P) u, ∫ ω, A ω * M' u ω ∂P = ∫ ω, A ω * M (r + u) ω ∂P - ∫ ω, A ω * M r ω ∂P := fun hA u => by
      refine Eq.trans ?_ (integral_sub (hA.integrable_mul (hML (r + u))) (hA.integrable_mul (hML r)))
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [M']; ring)
    have hD' : KF001D.Driving (2 * Sig) M' P := by
      refine ⟨hM'L, fun t => ?_, fun s t => ?_, hD.cont.mono fun ω hω => (hω.comp (continuous_const.add continuous_id)).sub continuous_const⟩
      · simp only [M']
        rw [integral_sub ((hML _).integrable one_le_two) ((hML _).integrable one_le_two), hMmean, hMmean, sub_zero]
      · rw [hM'c (hM'L s)]
        have sw : ∀ v, ∫ ω, M' s ω * M v ω ∂P = ∫ ω, M v ω * M' s ω ∂P := fun v => integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
        rw [sw, sw, hM'c (hML _), hM'c (hML _), hMcov, hMcov, hMcov, hMcov, min_add_add_left, min_self,
          min_eq_right (le_self_add : r ≤ r + t), min_eq_left (le_self_add : r ≤ r + s), min_comm t s]
        push_cast
        ring
    have hsol : ∀ᵐ ω ∂P, KF001D.IsSol lam (x r ω) (fun u => M' u ω) (fun u => x (r + u) ω) := by
      filter_upwards [hx] with ω hω
      refine ⟨hω.cont.comp (continuous_const.add continuous_id), fun t => ?_⟩
      have hc : Continuous fun u : ℝ => x u.toNNReal ω := hω.cont.comp continuous_real_toNNReal
      have e1 := hω.eqn (r + t)
      have e2 := hω.eqn r
      have e3 : KF001D.cint (fun u => x u ω) (r + t) = KF001D.cint (fun u => x u ω) r + KF001D.cint (fun u => x (r + u) ω) t := by
        unfold KF001D.cint
        rw [NNReal.coe_add, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 r) (hc.intervalIntegrable r (r + t))]
        congr 1
        have := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := t) (fun u : ℝ => x u.toNNReal ω) (r : ℝ)
        rw [add_zero] at this
        rw [← this]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le t.coe_nonneg] at hu
        simp only
        rw [Real.toNNReal_add r.coe_nonneg hu.1, Real.toNNReal_coe]
      rw [e1, e3, e2]
      simp only [M']
      ring
    have hm' := KF001D.ae_eq_mild hD' hsol h
    have hz : ∀ u, ∫ ω, x r ω * M' u ω ∂P = 0 := fun u => by
      have sw : ∫ ω, x r ω * M' u ω ∂P = ∫ ω, M' u ω * x r ω ∂P := integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
      rw [sw]
      refine hcausal r (hM'L u) ?_ fun v hv => ?_
      · have c0 : ∀ v, ∫ ω, x₀ ω * M v ω ∂P = 0 := fun v => by
          have hiv : IndepFun x₀ (M v) P := hi.comp (φ := id) (ψ := fun f : ℝ≥0 → ℝ => √(2 * Sig) * f v) measurable_id (by fun_prop)
          rw [hiv.integral_fun_mul_eq_mul_integral hx0L.aestronglyMeasurable (hML v).aestronglyMeasurable, hx0m, zero_mul]
        have : ∫ ω, M' u ω * x₀ ω ∂P = ∫ ω, x₀ ω * M' u ω ∂P := integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
        rw [this, hM'c hx0L, c0, c0, sub_zero]
      · have : ∫ ω, M' u ω * M v ω ∂P = ∫ ω, M v ω * M' u ω ∂P := integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
        rw [this, hM'c (hML v), hMcov, hMcov, min_eq_left (hv.trans le_self_add), min_eq_left hv, sub_self]
    have e0 := KF001D.integral_mul_noisePart_eq_zero (a := lam) hD' h (hxL r) hz
    have e1 : ∫ ω, x r ω * x (r + h) ω ∂P
        = ∫ ω, (Real.exp (-lam * h) * (x r ω * x r ω) + x r ω * KF001D.noisePart lam (fun u => M' u ω) h) ∂P :=
      integral_congr_ae (hm'.mono fun ω hω => by simp only at hω ⊢; rw [hω]; ring)
    have e4 := integral_add (((hxL r).integrable_mul (hxL r)).const_mul (Real.exp (-lam * h))) ((hxL r).integrable_mul (KF001D.memLp_noisePart (a := lam) hD' h))
    simp only [Pi.mul_apply] at e4
    rw [e1, e4, integral_const_mul, hvar, e0, add_zero, mul_comm]
  refine ⟨gaussian_of_near G G0 hnear, fun t => (hnear t).integral_eq_zero G G0, fun t r => ?_⟩
  rcases le_total t r with h | h
  · obtain ⟨d, rfl⟩ := exists_add_of_le h
    rw [hstep, NNReal.coe_add, show (t : ℝ) - (t + d) = -d by ring, abs_neg, abs_of_nonneg d.coe_nonneg]
  · obtain ⟨d, rfl⟩ := exists_add_of_le h
    have : ∫ ω, x (r + d) ω * x r ω ∂P = ∫ ω, x r ω * x (r + d) ω ∂P := integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
    rw [this, hstep, NNReal.coe_add, show (r : ℝ) + d - r = d by ring, abs_of_nonneg d.coe_nonneg]

/-- KE-B1. As a process on `[0, ∞)` the stationary hidden state of 001D has the law of the signal of this stage. -/
theorem hidden_law {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {μ : Measure Ω'} {s : ℝ → Ω' → ℝ} (hs : IsSignal μ s (ouDens lam Sig))
    (hW : IsBrownianReal W P) (hl : 0 < lam) (hS : 0 ≤ Sig) (h0 : AEMeasurable x₀ P)
    (hlaw : P.map x₀ = gaussianReal 0 (Sig / lam).toNNReal) (hi : IndepFun x₀ (fun ω t => W t ω) P)
    (hx : ∀ᵐ ω ∂P, KF001D.IsSol lam (x₀ ω) (fun t => √(2 * Sig) * W t ω) (fun t => x t ω)) (hm : ∀ t, Measurable (x t)) :
    P.map (fun ω (t : ℝ≥0) => x t ω) = μ.map (fun ω (t : ℝ≥0) => s t ω) := by
  obtain ⟨g, g0, gc⟩ := hidden_cov hW hl hS h0 hlaw hi hx
  refine gaussian_law_eq (X' := fun (t : ℝ≥0) => s t) g (hs.gauss.comp_right fun t : ℝ≥0 => (t : ℝ)) g0 (fun t => hs.mean t) hm (fun t => hs.meas t) fun t r => ?_
  rw [gc, hs.cov, ou_transform hl hS]

end Hidden

end RLT.KF004
