/-
RLT-KF-005, part 5: a nonzero band-limited Gaussian signal with continuous paths, for the control NC-I02: an Ornstein-Uhlenbeck signal
smoothed by the kernel whose transform is the tent on `[-1, 1]`. Also: the interval symbols are total for every admissible density.
-/
import RltKf005.Impulse
import RltKf004.Controls

namespace RLT.KF005

open MeasureTheory ProbabilityTheory Set Filter Topology RLT.KF004
open scoped FourierTransform

section Kernel

/-- The tent on `[-1, 1]`. -/
noncomputable def tent (ω : ℝ) : ℝ :=
  max (1 - |ω|) 0

/-- Its transform. -/
noncomputable def tentKer (u : ℝ) : ℝ :=
  ∫ ω, tent ω * Real.cos (u * ω)

theorem tent_cont : Continuous tent := by unfold tent; fun_prop

theorem tent_nonneg (ω : ℝ) : 0 ≤ tent ω := le_max_right _ _

theorem tent_neg (ω : ℝ) : tent (-ω) = tent ω := by simp [tent]

theorem tent_out {ω : ℝ} (h : 1 ≤ |ω|) : tent ω = 0 := max_eq_right (by linarith)

theorem tent_in {ω : ℝ} (h : |ω| ≤ 1) : tent ω = 1 - |ω| := max_eq_left (by linarith)

theorem tent_supp : HasCompactSupport tent :=
  HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun ω hω => tent_out (by
    by_contra h
    exact hω (abs_le.1 (not_le.1 h).le))

theorem tent_int : Integrable tent := tent_cont.integrable_of_hasCompactSupport tent_supp

theorem tentKer_cont : Continuous tentKer :=
  continuous_of_dominated (bound := fun ω => tent ω) (fun u => (tent_cont.mul (by fun_prop)).aestronglyMeasurable)
    (fun u => Eventually.of_forall fun ω => by
      rw [norm_mul, Real.norm_of_nonneg (tent_nonneg ω)]
      exact mul_le_of_le_one_right (tent_nonneg ω) (Real.abs_cos_le_one _)) tent_int
    (Eventually.of_forall fun ω => by fun_prop)

theorem tentKer_neg (u : ℝ) : tentKer (-u) = tentKer u := by simp [tentKer]

theorem tentKer_abs_le (u : ℝ) : |tentKer u| ≤ ∫ ω, tent ω :=
  norm_integral_le_of_norm_le (f := fun ω => tent ω * Real.cos (u * ω)) tent_int (Eventually.of_forall fun ω => by
    rw [norm_mul, Real.norm_of_nonneg (tent_nonneg ω)]
    exact mul_le_of_le_one_right (tent_nonneg ω) (Real.abs_cos_le_one _))

/-- `u² K(u) = 2 (1 - cos u)`. -/
theorem sq_mul_tentKer (u : ℝ) : u ^ 2 * tentKer u = 2 * (1 - Real.cos u) := by
  set f : ℝ → ℝ := fun ω => tent ω * Real.cos (u * ω)
  have hf : Continuous f := tent_cont.mul (by fun_prop)
  have h1 : tentKer u = ∫ ω in (-1 : ℝ)..1, f ω := by
    rw [intervalIntegral.integral_of_le (by norm_num), tentKer]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hω => ?_).symm
    have : 1 ≤ |ω| := by
      by_contra h
      have := abs_lt.1 (not_le.1 h)
      exact hω ⟨this.1, this.2.le⟩
    simp only [tent_out this, zero_mul]
  have h2 : ∫ ω in (-1 : ℝ)..0, f ω = ∫ ω in (0 : ℝ)..1, f ω := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) f
    rw [neg_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun ω _ => ?_
    simp [f, tent_neg]
  have h3 : u ^ 2 * ∫ ω in (0 : ℝ)..1, f ω = 1 - Real.cos u := by
    have e : ∫ ω in (0 : ℝ)..1, u ^ 2 * f ω = ∫ ω in (0 : ℝ)..1, u ^ 2 * ((1 - ω) * Real.cos (u * ω)) :=
      intervalIntegral.integral_congr fun ω hω => by
        rw [uIcc_of_le zero_le_one] at hω
        simp only [f]
        rw [tent_in (by rw [abs_of_nonneg hω.1]; exact hω.2), abs_of_nonneg hω.1]
    have hd : ∀ ω ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun ω => u * ((1 - ω) * Real.sin (u * ω)) - Real.cos (u * ω)) (u ^ 2 * ((1 - ω) * Real.cos (u * ω))) ω :=
      fun ω _ => by
        have a : HasDerivAt (fun ω : ℝ => u * ω) u ω := by simpa using (hasDerivAt_id ω).const_mul u
        have b : HasDerivAt (fun ω : ℝ => 1 - ω) (-1) ω := by simpa using (hasDerivAt_id ω).const_sub 1
        convert ((b.mul a.sin).const_mul u).sub a.cos using 1
        ring
    rw [← intervalIntegral.integral_const_mul, e,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp
    ring
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ 0) (hf.intervalIntegrable 0 _), h2]
  linarith

theorem exists_tentKer_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, |tentKer u| ≤ C * (1 + u ^ 2)⁻¹ := by
  have h0 : 0 ≤ ∫ ω, tent ω := integral_nonneg tent_nonneg
  refine ⟨(∫ ω, tent ω) + 4, by positivity, fun u => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h1 := tentKer_abs_le u
  have h2 : |tentKer u| * u ^ 2 ≤ 4 := by
    rw [← abs_of_nonneg (sq_nonneg u), ← abs_mul, mul_comm, sq_mul_tentKer, abs_le]
    constructor <;> linarith [Real.neg_one_le_cos u, Real.cos_le_one u]
  linarith

theorem tentKer_int : Integrable tentKer := by
  obtain ⟨C, -, hC⟩ := exists_tentKer_bound
  exact (integrable_inv_one_add_sq.const_mul C).mono' tentKer_cont.aestronglyMeasurable (Eventually.of_forall hC)

/-- Fourier inversion for the tent. -/
theorem tentKer_transform (ω : ℝ) : ∫ u, tentKer u * Real.cos (u * ω) = 2 * Real.pi * tent ω := by
  set f : ℝ → ℂ := fun ω => ((tent ω : ℝ) : ℂ)
  have hfc : Continuous f := Complex.continuous_ofReal.comp tent_cont
  have hfi : Integrable f := tent_int.ofReal
  have odd0 : ∀ g : ℝ → ℝ, (∀ v, g (-v) = g v) → ∀ a : ℝ, ∫ v, g v * Real.sin (a * v) = 0 := fun g hg a => by
    have h := integral_neg_eq_self (fun v => g v * Real.sin (a * v)) volume
    simp only [hg, mul_neg, Real.sin_neg, integral_neg] at h
    linarith
  have cs : ∀ (g : ℝ → ℝ), Integrable g → (∀ v, g (-v) = g v) → ∀ a : ℝ,
      ∫ v : ℝ, Complex.exp (((a * v : ℝ) : ℂ) * Complex.I) * ((g v : ℝ) : ℂ) = ((∫ v, g v * Real.cos (a * v) : ℝ) : ℂ) := fun g hg he a => by
    have i1 : Integrable fun v => g v * Real.cos (a * v) := hg.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun v => Real.abs_cos_le_one _)
    have i2 : Integrable fun v => g v * Real.sin (a * v) := hg.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun v => Real.abs_sin_le_one _)
    have e : ∀ v : ℝ, Complex.exp (((a * v : ℝ) : ℂ) * Complex.I) * ((g v : ℝ) : ℂ)
        = ((g v * Real.cos (a * v) : ℝ) : ℂ) + ((g v * Real.sin (a * v) : ℝ) : ℂ) * Complex.I := fun v => by
      rw [Complex.exp_mul_I]; push_cast; ring
    have h2 := integral_add (i1.ofReal (𝕜 := ℂ)) ((i2.ofReal (𝕜 := ℂ)).mul_const Complex.I)
    rw [integral_congr_ae (Eventually.of_forall e)]
    refine h2.trans ?_
    rw [integral_mul_const]
    have a1 : ∫ v, ((g v * Real.cos (a * v) : ℝ) : ℂ) = ((∫ v, g v * Real.cos (a * v) : ℝ) : ℂ) := integral_complex_ofReal
    have a2 : ∫ v, ((g v * Real.sin (a * v) : ℝ) : ℂ) = ((∫ v, g v * Real.sin (a * v) : ℝ) : ℂ) := integral_complex_ofReal
    refine (congrArg₂ (fun p q : ℂ => p + q * Complex.I) a1 a2).trans ?_
    rw [odd0 g he]
    simp
  have hF : ∀ ξ : ℝ, 𝓕 f ξ = ((tentKer (2 * Real.pi * ξ) : ℝ) : ℂ) := fun ξ => by
    rw [Real.fourier_eq', ← tentKer_neg, tentKer, ← cs tent tent_int tent_neg]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [smul_eq_mul, f]
    congr 3
    simp
    ring
  have hki : Integrable fun ξ : ℝ => tentKer (2 * Real.pi * ξ) := tentKer_int.comp_mul_left' (by positivity)
  have hFi : Integrable (𝓕 f) := by
    rw [show 𝓕 f = fun ξ => ((tentKer (2 * Real.pi * ξ) : ℝ) : ℂ) from funext hF]
    exact hki.ofReal
  have hinv := hfi.fourierInv_fourier_eq hFi (v := ω) hfc.continuousAt
  rw [Real.fourierInv_eq'] at hinv
  have hinv' : ((∫ ξ, tentKer (2 * Real.pi * ξ) * Real.cos (2 * Real.pi * ω * ξ) : ℝ) : ℂ) = ((tent ω : ℝ) : ℂ) := by
    rw [← cs _ hki fun v => by rw [mul_neg, tentKer_neg]]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun v => ?_)) hinv
    simp only [smul_eq_mul, hF]
    congr 3
    simp
    ring
  have h := Complex.ofReal_injective hinv'
  have hsub := Measure.integral_comp_mul_left (fun u : ℝ => tentKer u * Real.cos (u * ω)) (2 * Real.pi)
  rw [abs_of_pos (by positivity), smul_eq_mul] at hsub
  have e : ∫ ξ, tentKer (2 * Real.pi * ξ) * Real.cos (2 * Real.pi * ω * ξ) = ∫ ξ, tentKer (2 * Real.pi * ξ) * Real.cos (2 * Real.pi * ξ * ω) :=
    integral_congr_ae (Eventually.of_forall fun ξ => by simp only; congr 2; ring)
  rw [e, hsub] at h
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  rw [← h, ← mul_assoc, mul_inv_cancel₀ hπ, one_mul]

/-- The kernel moved to `t` multiplies the symbol of the evaluation at `t` by `2π tent`. -/
theorem tentKer_cas (t ω : ℝ) : ∫ u, tentKer (t - u) * cas u ω = cas t ω * (2 * Real.pi * tent ω) := by
  have h1 := integral_sub_left_eq_self (fun v => tentKer v * cas (t - v) ω) volume t
  simp only [sub_sub_cancel] at h1
  rw [h1]
  have i1 : Integrable fun v => tentKer v * Real.cos (v * ω) := tentKer_int.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun v => Real.abs_cos_le_one _)
  have i2 : Integrable fun v => tentKer v * Real.sin (v * ω) := tentKer_int.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun v => Real.abs_sin_le_one _)
  have h0 : ∫ v, tentKer v * Real.sin (v * ω) = 0 := by
    have h := integral_neg_eq_self (fun v => tentKer v * Real.sin (v * ω)) volume
    simp only [tentKer_neg, neg_mul, mul_neg, Real.sin_neg, integral_neg] at h
    linarith
  have e : ∀ v, tentKer v * cas (t - v) ω = cas t ω * (tentKer v * Real.cos (v * ω)) + (Real.sin (t * ω) - Real.cos (t * ω)) * (tentKer v * Real.sin (v * ω)) := fun v => by
    simp only [cas, sub_mul, Real.cos_sub, Real.sin_sub]; ring
  simp only [e]
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, h0, tentKer_transform]
  ring

end Kernel

/-- The density of the band-limited signal. -/
noncomputable def bandDens (ω : ℝ) : ℝ :=
  (2 * Real.pi * tent ω) ^ 2 * ouDens 1 1 ω

theorem bandDens_signal : SignalDensity bandDens where
  meas := ((tent_cont.measurable.const_mul _).pow_const 2).mul (ouDens_signal one_pos zero_le_one).meas
  nonneg ω := mul_nonneg (sq_nonneg _) (ouDens_pos one_pos one_pos ω).le
  even ω := by simp only [bandDens, tent_neg, (ouDens_signal one_pos zero_le_one).even]
  integrable := by
    have hc : Continuous bandDens := ((continuous_const.mul tent_cont).pow 2).mul (continuous_ouDens one_pos 1)
    refine hc.integrable_of_hasCompactSupport (tent_supp.mono fun ω hω h0 => hω ?_)
    simp [bandDens, h0]

theorem bandDens_out {ω : ℝ} (h : 1 ≤ |ω|) : bandDens ω = 0 := by simp [bandDens, tent_out h]

theorem bandDens_in {ω : ℝ} (h : |ω| < 1) : 0 < bandDens ω := by
  have : 0 < tent ω := by rw [tent_in h.le]; linarith
  have h2 := ouDens_pos (lam := 1) (Sig := 1) one_pos one_pos ω
  unfold bandDens
  positivity

/-- A Gaussian signal with continuous paths whose density is positive on `(-1, 1)` and zero outside. -/
theorem exists_band : ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (s : ℝ → Ω → ℝ), IsProbabilityMeasure P ∧ IsSignal P s bandDens := by
  obtain ⟨Ω, mΩ, P, x, hP, hx, -⟩ := exists_ou (lam := 1) (Sig := 1) one_pos zero_le_one
  obtain ⟨C, hC0, hC⟩ := exists_tentKer_bound
  set w : ℝ → ℝ := fun u => (1 + u ^ 2)⁻¹
  have hw : Measurable w := by fun_prop
  have hw0 : ∀ u, 0 < w u := fun u => by simp only [w]; positivity
  set ν : Measure ℝ := volume.withDensity fun u => ENNReal.ofReal (w u)
  have hν : IsFiniteMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact integrable_inv_one_add_sq.lintegral_lt_top⟩
  have iν : ∀ g : ℝ → ℝ, ∫ u, g u ∂ν = ∫ u, w u * g u := fun g => by
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun u => by simp only [smul_eq_mul, ENNReal.toReal_ofReal (hw0 u).le])
  have jν : ∀ g : ℝ → ℝ, Integrable g ν ↔ Integrable fun u => w u * g u := fun g => by
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integrable_congr (Eventually.of_forall fun u => by simp only [smul_eq_mul, ENNReal.toReal_ofReal (hw0 u).le])
  -- the weight of the time `t`
  set k : ℝ → ℝ → ℝ := fun t u => tentKer (t - u) * (1 + u ^ 2)
  have hkc : ∀ t, Continuous (k t) := fun t => (tentKer_cont.comp (by fun_prop)).mul (by fun_prop)
  have hkb : ∀ t u, |k t u| ≤ 2 * C * (1 + t ^ 2) := fun t u => by
    have h1 := hC (t - u)
    have h2 : 1 + u ^ 2 ≤ 2 * (1 + t ^ 2) * (1 + (t - u) ^ 2) := by nlinarith [sq_nonneg (2 * t - u), sq_nonneg (t * (t - u)), sq_nonneg t, sq_nonneg (t - u)]
    simp only [k]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + u ^ 2)]
    calc |tentKer (t - u)| * (1 + u ^ 2) ≤ C * (1 + (t - u) ^ 2)⁻¹ * (2 * (1 + t ^ 2) * (1 + (t - u) ^ 2)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by field_simp
  have hwk : ∀ t u, ∀ y : ℝ, w u * (k t u * y) = tentKer (t - u) * y := fun t u y => by
    simp only [w, k]; field_simp
  have hxm := hx.uncurry
  -- almost every path is integrable for the weight
  set G : Set Ω := {z | Integrable (fun u => x u z) ν}
  have hG : MeasurableSet G := measurableSet_integrable (f := fun z u => x u z) (hxm.comp measurable_swap).stronglyMeasurable
  have hvar : ∀ u, ∫ z, x u z ^ 2 ∂P = ∫ z, x 0 z ^ 2 ∂P := fun u => by
    simp only [pow_two]
    rw [hx.cov, hx.cov]
    simp
  have hGa : ∀ᵐ z ∂P, z ∈ G := by
    have hi : Integrable (fun p : Ω × ℝ => x p.2 p.1) (P.prod ν) := by
      have hm : AEStronglyMeasurable (fun p : Ω × ℝ => x p.2 p.1) (P.prod ν) := (hxm.comp measurable_swap).aestronglyMeasurable
      rw [integrable_prod_iff' hm]
      refine ⟨Eventually.of_forall fun u => (hx.memLp u).integrable one_le_two, ?_⟩
      refine Integrable.of_bound (C := 1 + ∫ z, x 0 z ^ 2 ∂P) ?_ (Eventually.of_forall fun u => ?_)
      · exact ((hxm.comp measurable_swap).norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
      · rw [Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _), ← hvar u]
        have := integral_mono (((hx.memLp u).integrable one_le_two).norm) ((integrable_const (1 : ℝ)).add (hx.memLp u).integrable_sq) (fun z => by
          simp only [Pi.add_apply, Real.norm_eq_abs]
          nlinarith [sq_abs (x u z), sq_nonneg (|x u z| - 1), abs_nonneg (x u z)])
        refine this.trans (le_of_eq ?_)
        simp only [Pi.add_apply]
        rw [integral_add (integrable_const _) (hx.memLp u).integrable_sq]
        simp
    exact hi.prod_right_ae
  -- the smoothed signal, set to zero on the exceptional paths
  set s : ℝ → Ω → ℝ := fun t => G.indicator fun z => ∫ u, k t u * x u z ∂ν
  have hsG : ∀ t, (fun z => ∫ u, k t u * x u z ∂ν) =ᵐ[P] s t := fun t => hGa.mono fun z hz =>
    (indicator_of_mem hz fun z => ∫ u, k t u * x u z ∂ν).symm
  have hsym : ∀ t, Sym P (spec (ouDens 1 1)) x cas (s t) fun ω => cas t ω * (2 * Real.pi * tent ω) := fun t => by
    have h := hx.sym_weighted ν (hkc t).measurable (hkb t)
    have e : (fun ω => ∫ u, k t u * cas u ω ∂ν) = fun ω => cas t ω * (2 * Real.pi * tent ω) := funext fun ω => by
      rw [iν]
      simp only [hwk]
      exact tentKer_cas t ω
    rw [e] at h
    refine ⟨h.1.ae_eq (hsG t), h.2.1, fun A a hA ha h0 => ?_⟩
    rw [← h.2.2 A a hA ha h0]
    exact integral_congr_ae ((hsG t).mono fun z hz => by simp only [hz])
  have hn := fun t => (hsym t).near hx.memLp
  refine ⟨Ω, mΩ, P, s, hP, ⟨bandDens_signal, fun t => ?_, fun z => ?_, gaussian_of_near hx.gauss hx.mean hn, fun t => (hn t).integral_eq_zero hx.gauss hx.mean,
    fun t r => ?_⟩⟩
  · refine Measurable.indicator ?_ hG
    have : Measurable fun p : Ω × ℝ => k t p.2 * x p.2 p.1 := ((hkc t).measurable.comp measurable_snd).mul (hxm.comp measurable_swap)
    exact (this.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  · by_cases hz : z ∈ G
    · have e : (fun t => s t z) = fun t => ∫ u, k t u * x u z ∂ν := funext fun t => indicator_of_mem hz _
      rw [e, continuous_iff_continuousAt]
      intro t₀
      refine continuousAt_of_dominated (bound := fun u => 2 * C * (1 + (|t₀| + 1) ^ 2) * ‖x u z‖) ?_ ?_ ((show Integrable (fun u => x u z) ν from hz).norm.const_mul _)
        (Eventually.of_forall fun u => ?_)
      · exact Eventually.of_forall fun t => ((hkc t).mul (hx.cont z)).aestronglyMeasurable
      · filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with t ht
        refine Eventually.of_forall fun u => ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ((hkb t u).trans ?_) (norm_nonneg _)
        have h1 : |t| ≤ |t₀| + 1 := by
          have := abs_sub_abs_le_abs_sub t t₀
          rw [Metric.mem_ball, Real.dist_eq] at ht
          linarith
        have h2 : t ^ 2 ≤ (|t₀| + 1) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have : 0 ≤ 2 * C := by positivity
        nlinarith
      · exact (((tentKer_cont.comp (by fun_prop : Continuous fun t : ℝ => t - u)).mul continuous_const).mul continuous_const).continuousAt
    · have e : (fun t => s t z) = fun _ => 0 := funext fun t => indicator_of_notMem hz _
      rw [e]
      exact continuous_const
  · have ho := ouDens_signal (lam := 1) (Sig := 1) one_pos zero_le_one
    rw [(hsym t).integral_mul hx.memLp (memLp_cas hx.dens) hx.gram (hsym r), ← integral_cas_mul bandDens_signal, integral_spec ho.meas ho.nonneg,
      integral_spec bandDens_signal.meas bandDens_signal.nonneg]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [bandDens]
    ring

section Total

theorem spanSin_symm (ω : ℝ) : spanSin ⟨-1, 1⟩ ω = 0 := by
  have := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) fun v => Real.sin (v * ω)
  simp only [neg_mul, Real.sin_neg, intervalIntegral.integral_neg, neg_neg] at this
  simp only [spanSin]
  linarith

theorem spanCos_symm_ne : ∀ᵐ ω, spanCos ⟨-1, 1⟩ ω ≠ 0 := by
  have hc : ({ω : ℝ | Real.sin ω = 0}).Countable := by
    refine (countable_range fun n : ℤ => (n : ℝ) * Real.pi).mono fun ω hω => ?_
    obtain ⟨n, hn'⟩ := Real.sin_eq_zero_iff.1 hω
    exact ⟨n, hn'⟩
  filter_upwards [compl_mem_ae_iff.2 (hc.measure_zero volume)] with ω hω hφ
  have h1 := mul_spanCos ⟨-1, 1⟩ ω
  simp only [one_mul, neg_mul, Real.sin_neg, sub_neg_eq_add] at h1
  rw [hφ, mul_zero] at h1
  exact hω (show Real.sin ω = 0 by linarith)

/-- The interval symbols are total in `L²(S dω)`. -/
theorem near_spanCas {S : ℝ → ℝ} (hS : Admissible S) {p : ℝ → ℝ} (hp : MemLp p 2 (spec S)) : Near (spec S) spanCas p := by
  have hcas : ∀ a, (fun ω => cas a ω * spanCos ⟨-1, 1⟩ ω) = spanCas ⟨-1 + a, 1 + a⟩ := fun a => funext fun ω => by
    obtain ⟨e1, e2⟩ := spanFT_add ⟨-1, 1⟩ a ω
    rw [spanCas_eq, e1, e2, spanSin_symm, cas]
    ring
  have h1 := dense_cas hS.meas hS.nonneg (memLp_spanCos hS ⟨-1, 1⟩) spanCos_symm_ne hp
  refine near_of_orth (memLp_spanCas hS) hp fun A hA h0 => h1.orth (fun a => ?_) hA fun a => ?_
  · rw [hcas]; exact memLp_spanCas hS _
  · rw [← h0 ⟨-1 + a, 1 + a⟩, ← hcas]

theorem integral_sub_sq' {α : Type*} [mα : MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ a, (f a - g a) ^ 2 ∂μ = ∫ a, f a * f a ∂μ - 2 * ∫ a, f a * g a ∂μ + ∫ a, g a * g a ∂μ := by
  have a1 := integral_sub (hf.integrable_mul hf) ((hf.integrable_mul hg).const_mul 2)
  have a2 := integral_add ((hf.integrable_mul hf).sub ((hf.integrable_mul hg).const_mul 2)) (hg.integrable_mul hg)
  simp only [Pi.mul_apply, Pi.sub_apply, integral_const_mul] at a1 a2
  rw [← a1, ← a2]
  exact integral_congr_ae (Eventually.of_forall fun a => by ring)

/-- A variable whose moments with the observation and with itself are those of a symbol `p` has the symbol `p`. -/
theorem sym_of_moments {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {Y : Span → Ω → ℝ} {S : ℝ → ℝ} (hS : Admissible S)
    (hY : ∀ I, MemLp (Y I) 2 P) (hg : ∀ I J, ∫ ω, Y I ω * Y J ω ∂P = ∫ ω, spanCas I ω * spanCas J ω ∂spec S) {Z : Ω → ℝ} {p : ℝ → ℝ} (hZ : MemLp Z 2 P)
    (hp : MemLp p 2 (spec S)) (h1 : ∀ I, ∫ ω, Z ω * Y I ω ∂P = ∫ ω, p ω * spanCas I ω ∂spec S) (h2 : ∫ ω, Z ω * Z ω ∂P = ∫ ω, p ω * p ω ∂spec S) :
    Sym P (spec S) Y spanCas Z p := by
  have hx := memLp_spanCas hS
  have key : ∀ c : Span →₀ ℝ, ∫ ω, (Z ω - comb Y c ω) ^ 2 ∂P = ∫ ω, (p ω - comb spanCas c ω) ^ 2 ∂spec S := fun c => by
    have hs := Sym.comb (Sym.self hY hx) c
    have e3 := hs.integral_mul hY hx hg hs
    have e4 : ∫ ω, Z ω * comb Y c ω ∂P = ∫ ω, p ω * comb spanCas c ω ∂spec S := by
      rw [integral_mul_comb hY hZ, integral_mul_comb hx hp]
      exact Finset.sum_congr rfl fun I _ => by rw [h1]
    rw [integral_sub_sq' hZ hs.1, integral_sub_sq' hp hs.2.1, e3, e4, h2]
  have hnear : Near P Y Z := ⟨hZ, fun ε hε => by
    obtain ⟨c, hc⟩ := (near_spanCas hS hp).2 ε hε
    exact ⟨c, by rw [key]; exact hc⟩⟩
  obtain ⟨q, hq⟩ := exists_sym hY hx hg hnear
  -- the two symbols agree
  have hd : MemLp (fun ω => p ω - q ω) 2 (spec S) := hp.sub hq.2.1
  have h0 : ∀ I, ∫ ω, (p ω - q ω) * spanCas I ω ∂spec S = 0 := fun I => by
    have e := hq.2.2 (Y I) (spanCas I) (hY I) (hx I) fun J => hg I J
    have a := integral_sub (hp.integrable_mul (hx I)) (hq.2.1.integrable_mul (hx I))
    simp only [Pi.mul_apply] at a
    simp only [sub_mul]
    rw [a, ← h1, sub_eq_zero]
    simpa only [mul_comm] using e
  have hz := (near_spanCas hS hd).orth hx hd h0
  have hz' : (fun ω => p ω - q ω) =ᵐ[spec S] 0 :=
    ((integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg _) (hd.integrable_mul hd)).1 hz).mono fun ω hω => mul_self_eq_zero.1 hω
  refine ⟨hZ, hp, fun A a hA ha h => (hq.2.2 A a hA ha h).trans (integral_congr_ae (hz'.mono fun ω hω => ?_))⟩
  simp only [show p ω = q ω from sub_eq_zero.1 hω]

end Total

end RLT.KF005
