/-
RLT-KF-001D: a Brownian motion with continuous paths exists, and so does the whole relay model for all parameters.
Mathlib provides the pre-Brownian process through Kolmogorov's extension theorem; the continuous version is built here by
dyadic chaining (Kolmogorov-Chentsov for this one process). Row identifiers: REGISTRATION.md.
-/
import RltKf001D.Relay

namespace RLT.KF001D

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

/-! ### One path -/

/-- Rounding down to the dyadic grid of level `n`. -/
noncomputable def dyad (n : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊(2 : ℝ≥0) ^ n * t⌋₊ : ℝ≥0) / 2 ^ n

theorem dyad_le (n : ℕ) (t : ℝ≥0) : dyad n t ≤ t := by
  rw [dyad, div_le_iff₀ (by positivity), mul_comm t]
  exact Nat.floor_le zero_le

theorem sub_dyad_le (n : ℕ) (t : ℝ≥0) : t - dyad n t ≤ 1 / 2 ^ n := by
  rw [tsub_le_iff_right, dyad, ← add_div, le_div_iff₀ (by positivity), mul_comm t, add_comm]
  exact (Nat.lt_floor_add_one _).le

/-- The increments of `f` over all dyadic cells of level `n` in `[0, n+1]` are at most `(9/10)^n`, from some level on. -/
def SmallCells (f : ℝ≥0 → ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ k < (n + 1) * 2 ^ n, |f (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) - f ((k : ℝ≥0) / 2 ^ n)| ≤ (9 / 10 : ℝ) ^ n

theorem floor_lt_of_le {n : ℕ} {t : ℝ≥0} (ht : t ≤ n) : ⌊(2 : ℝ≥0) ^ n * t⌋₊ < (n + 1) * 2 ^ n := by
  rw [Nat.floor_lt zero_le]
  push_cast
  have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
  calc (2 : ℝ≥0) ^ n * t ≤ 2 ^ n * n := by gcongr
    _ < 2 ^ n * (n + 1) := by gcongr; exact lt_add_one _
    _ = (n + 1) * 2 ^ n := mul_comm _ _

/-- One refinement step moves the sampled value by at most one cell. -/
theorem step_le {f : ℝ≥0 → ℝ} {N n : ℕ} (hN : ∀ n ≥ N, ∀ k < (n + 1) * 2 ^ n,
    |f (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) - f ((k : ℝ≥0) / 2 ^ n)| ≤ (9 / 10 : ℝ) ^ n) (hn : N ≤ n) {t : ℝ≥0} (ht : t ≤ n) :
    |f (dyad (n + 1) t) - f (dyad n t)| ≤ (9 / 10 : ℝ) ^ (n + 1) := by
  set k := ⌊(2 : ℝ≥0) ^ n * t⌋₊ with hk
  have hd : dyad n t = ((2 * k : ℕ) : ℝ≥0) / 2 ^ (n + 1) := by
    rw [dyad, ← hk, pow_succ, mul_comm (2 ^ n : ℝ≥0) 2]
    push_cast
    rw [mul_div_mul_left _ _ two_ne_zero]
  have h1 : 2 * k ≤ ⌊(2 : ℝ≥0) ^ (n + 1) * t⌋₊ := by
    refine Nat.le_floor ?_
    have := Nat.floor_le (a := (2 : ℝ≥0) ^ n * t) zero_le
    push_cast
    calc (2 : ℝ≥0) * k ≤ 2 * (2 ^ n * t) := by gcongr
      _ = 2 ^ (n + 1) * t := by rw [pow_succ]; ring
  have h2 : ⌊(2 : ℝ≥0) ^ (n + 1) * t⌋₊ < 2 * k + 2 := by
    rw [Nat.floor_lt zero_le]
    have := Nat.lt_floor_add_one ((2 : ℝ≥0) ^ n * t)
    push_cast
    calc (2 : ℝ≥0) ^ (n + 1) * t = 2 * (2 ^ n * t) := by rw [pow_succ]; ring
      _ < 2 * (k + 1) := by gcongr
      _ = 2 * k + 2 := by ring
  have h3 : ⌊(2 : ℝ≥0) ^ (n + 1) * t⌋₊ < (n + 1 + 1) * 2 ^ (n + 1) :=
    floor_lt_of_le (ht.trans (by push_cast; exact le_self_add))
  rcases (by omega : ⌊(2 : ℝ≥0) ^ (n + 1) * t⌋₊ = 2 * k ∨ ⌊(2 : ℝ≥0) ^ (n + 1) * t⌋₊ = 2 * k + 1) with h | h
  · rw [hd, dyad, h, sub_self, abs_zero]
    positivity
  · rw [hd, dyad, h]
    exact hN (n + 1) (by omega) (2 * k) (by omega)

/-- Two times within one cell width give sampled values within one cell. -/
theorem close_le {f : ℝ≥0 → ℝ} {N n : ℕ} (hN : ∀ n ≥ N, ∀ k < (n + 1) * 2 ^ n,
    |f (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) - f ((k : ℝ≥0) / 2 ^ n)| ≤ (9 / 10 : ℝ) ^ n) (hn : N ≤ n) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : t ≤ n) (hd : t ≤ s + 1 / 2 ^ n) : |f (dyad n t) - f (dyad n s)| ≤ (9 / 10 : ℝ) ^ n := by
  have h1 : ⌊(2 : ℝ≥0) ^ n * s⌋₊ ≤ ⌊(2 : ℝ≥0) ^ n * t⌋₊ := Nat.floor_le_floor (by gcongr)
  have h2 : ⌊(2 : ℝ≥0) ^ n * t⌋₊ < ⌊(2 : ℝ≥0) ^ n * s⌋₊ + 2 := by
    rw [Nat.floor_lt zero_le]
    have := Nat.lt_floor_add_one ((2 : ℝ≥0) ^ n * s)
    push_cast
    calc (2 : ℝ≥0) ^ n * t ≤ 2 ^ n * (s + 1 / 2 ^ n) := by gcongr
      _ = 2 ^ n * s + 1 := by field_simp
      _ < ⌊(2 : ℝ≥0) ^ n * s⌋₊ + 1 + 1 := by gcongr
      _ = ⌊(2 : ℝ≥0) ^ n * s⌋₊ + 2 := by ring
  rcases (by omega : ⌊(2 : ℝ≥0) ^ n * t⌋₊ = ⌊(2 : ℝ≥0) ^ n * s⌋₊ ∨ ⌊(2 : ℝ≥0) ^ n * t⌋₊ = ⌊(2 : ℝ≥0) ^ n * s⌋₊ + 1) with h | h
  · rw [dyad, dyad, h, sub_self, abs_zero]
    positivity
  · rw [dyad, dyad, h]
    exact hN n hn _ (floor_lt_of_le (hst.trans ht))

/-- A path with small dyadic cells has a continuous limit along the dyadic grids. -/
theorem SmallCells.exists_limit {f : ℝ≥0 → ℝ} (h : SmallCells f) :
    ∃ g : ℝ≥0 → ℝ, Continuous g ∧ ∀ t, Tendsto (fun n => f (dyad n t)) atTop (𝓝 (g t)) := by
  obtain ⟨N, hN⟩ := h
  have key : ∀ t : ℝ≥0, ∃ y, Tendsto (fun n => f (dyad n t)) atTop (𝓝 y) ∧
      ∀ n ≥ N, t ≤ n → |f (dyad n t) - y| ≤ 10 * (9 / 10 : ℝ) ^ n := by
    intro t
    have hstep : ∀ n₀ ≥ N, t ≤ n₀ → ∀ j, dist (f (dyad (n₀ + j) t)) (f (dyad (n₀ + (j + 1)) t))
        ≤ (9 / 10 : ℝ) ^ n₀ * (9 / 10 : ℝ) ^ j := by
      intro n₀ h1 h2 j
      rw [dist_comm, Real.dist_eq, ← add_assoc]
      refine (step_le hN (h1.le.trans (Nat.le_add_right _ _)) (h2.trans (by exact_mod_cast Nat.le_add_right _ _))).trans ?_
      rw [← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
    let n₁ := max N ⌈t⌉₊
    have ht₁ : t ≤ n₁ := (Nat.le_ceil t).trans (by exact_mod_cast le_max_right _ _)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (9 / 10 : ℝ) _ (by norm_num) (hstep n₁ (le_max_left _ _) ht₁))
    have hy' : Tendsto (fun n => f (dyad n t)) atTop (𝓝 y) := by
      rw [← tendsto_add_atTop_iff_nat n₁]
      exact hy.congr fun j => by rw [add_comm]
    refine ⟨y, hy', fun n hn htn => ?_⟩
    have := dist_le_of_le_geometric_of_tendsto₀ (9 / 10 : ℝ) _ (by norm_num) (hstep n hn htn)
      ((hy'.comp (tendsto_add_atTop_nat n)).congr fun j => by rw [Function.comp_apply, add_comm])
    rw [Real.dist_eq, add_zero] at this
    refine this.trans (le_of_eq ?_)
    ring
  choose g hg hb using key
  refine ⟨g, ?_, hg⟩
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨n₀, hn₀⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num)).const_mul
    21).eventually (gt_mem_nhds (show (21 * 0 : ℝ) < ε by simpa using hε)) |>.exists_forall_of_atTop
  let n := max n₀ (max N (⌈t⌉₊ + 1))
  have h1 : 21 * (9 / 10 : ℝ) ^ n < ε := hn₀ n (le_max_left _ _)
  have h2 : N ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : t + 1 ≤ n := by
    have : ((⌈t⌉₊ + 1 : ℕ) : ℝ≥0) ≤ n := by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
    refine le_trans ?_ this
    push_cast
    gcongr
    exact Nat.le_ceil t
  refine ⟨1 / 2 ^ n, by positivity, fun s hs => ?_⟩
  have hp : (1 / 2 ^ n : ℝ≥0) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ one_le_two
  have hs1 : s ≤ t + 1 / 2 ^ n := by
    rw [NNReal.dist_eq, abs_lt] at hs
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [hs.2]
  have hs2 : t ≤ s + 1 / 2 ^ n := by
    rw [NNReal.dist_eq, abs_lt] at hs
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [hs.1]
  have hsn : s ≤ n := hs1.trans ((add_le_add_right hp t).trans h3)
  have htn : t ≤ n := le_self_add.trans h3
  have hc : |f (dyad n s) - f (dyad n t)| ≤ (9 / 10 : ℝ) ^ n := by
    rcases le_total s t with h | h
    · rw [abs_sub_comm]
      exact close_le hN h2 h htn hs2
    · exact close_le hN h2 h hsn hs1
  have b1 := hb s n h2 hsn
  have b2 := hb t n h2 htn
  rw [Real.dist_eq]
  have e : g s - g t = -(f (dyad n s) - g s) + (f (dyad n s) - f (dyad n t)) + (f (dyad n t) - g t) := by ring
  rw [e]
  refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) ?_
  rw [abs_neg]
  linarith

/-! ### Small cells almost surely -/

/-- The fourth moment of the standard Gaussian law; its value plays no role. -/
noncomputable def fourth : ℝ := ∫ x, x ^ 4 ∂gaussianReal 0 1

theorem integrable_fourth (v : ℝ≥0) : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := v) 4).integrable_norm_pow (by norm_num)
  refine h.congr (.of_forall fun x => ?_)
  simp only [id]
  change ‖x‖ ^ 4 = x ^ 4
  rw [Real.norm_eq_abs, Even.pow_abs (by decide)]

theorem integral_fourth (v : ℝ≥0) : ∫ x, x ^ 4 ∂gaussianReal 0 v = fourth * v ^ 2 := by
  have h : gaussianReal 0 v = (gaussianReal 0 1).map (fun x => √v * x) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp
  rw [h, integral_map (by fun_prop) (by fun_prop), fourth, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [mul_pow, show √(v : ℝ) ^ 4 = (√(v : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt v.coe_nonneg]
  ring

section Tail
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

theorem tail_le (hX : IsPreBrownianReal X P) (s t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ |X s ω - X t ω|} ≤ ENNReal.ofReal (fourth * dist s t ^ 2 / ε ^ 4) := by
  have := hX.isGaussianProcess.isProbabilityMeasure
  obtain ⟨v, hv, hl⟩ : ∃ v : ℝ≥0, (v : ℝ) = dist s t ∧ HasLaw (X s - X t) (gaussianReal 0 v) P :=
    ⟨_, rfl, hX.hasLaw_sub s t⟩
  have hm : MeasurableSet {x : ℝ | ε ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
  have e : P {ω | ε ≤ |X s ω - X t ω|} = gaussianReal 0 v {x : ℝ | ε ≤ |x|} := by
    rw [← hl.map_eq, Measure.map_apply_of_aemeasurable hl.aemeasurable hm]
    rfl
  have h1 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun x : ℝ => by positivity)
    (integrable_fourth v) (ε ^ 4)
  rw [integral_fourth, hv] at h1
  have h2 : (gaussianReal 0 v).real {x : ℝ | ε ≤ |x|}
      ≤ (gaussianReal 0 v).real {x : ℝ | ε ^ 4 ≤ x ^ 4} := by
    refine measureReal_mono fun x hx => ?_
    have h3 : ε ≤ |x| := hx
    have := pow_le_pow_left₀ hε.le h3 4
    rwa [Even.pow_abs (by decide)] at this
  rw [e, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h1

theorem fourth_nonneg : 0 ≤ fourth := integral_nonneg fun x => by positivity

theorem small_cells_ae (hX : IsPreBrownianReal X P) : ∀ᵐ ω ∂P, SmallCells fun t => X t ω := by
  have := hX.isGaussianProcess.isProbabilityMeasure
  let E : ℕ → Set Ω := fun n => ⋃ k ∈ Finset.range ((n + 1) * 2 ^ n),
    {ω | (9 / 10 : ℝ) ^ n ≤ |X (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - X ((k : ℝ≥0) / 2 ^ n) ω|}
  have hE : ∀ n, P (E n) ≤ ENNReal.ofReal (fourth * ((n + 1) * (5000 / 6561 : ℝ) ^ n)) := by
    intro n
    have hk : ∀ k ∈ Finset.range ((n + 1) * 2 ^ n),
        P {ω | (9 / 10 : ℝ) ^ n ≤ |X (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - X ((k : ℝ≥0) / 2 ^ n) ω|}
          ≤ ENNReal.ofReal (fourth * ((1 / 2 ^ n) ^ 2) / ((9 / 10 : ℝ) ^ n) ^ 4) := fun k _ => by
      refine (tail_le hX _ _ (by positivity)).trans (le_of_eq ?_)
      congr 3
      rw [NNReal.dist_eq]
      push_cast
      rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hk).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    have h1 : (5000 / 6561 : ℝ) ^ n = 2 ^ n * (1 / 2 ^ n) ^ 2 / ((9 / 10 : ℝ) ^ n) ^ 4 := by
      rw [← pow_mul, mul_comm n 4, pow_mul, one_div, ← inv_pow, ← pow_mul, mul_comm n 2, pow_mul, ← mul_pow, ← div_pow]
      norm_num
    rw [h1]
    ring
  have hs : Summable fun n : ℕ => fourth * (((n : ℝ) + 1) * (5000 / 6561 : ℝ) ^ n) := by
    refine Summable.mul_left _ ?_
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (5000 / 6561 : ℝ)) (by norm_num)
    have h2 := summable_geometric_of_lt_one (r := (5000 / 6561 : ℝ)) (by norm_num) (by norm_num)
    refine (h1.add h2).congr fun n => ?_
    ring
  have hsum : ∑' n, P (E n) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hE)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  refine ⟨N, fun n hn k hk => ?_⟩
  have := hN n hn
  simp only [E, mem_iUnion, not_exists] at this
  exact (not_le.1 (this k (Finset.mem_range.2 hk))).le

/-- KD-X1, first part. Every pre-Brownian motion has a version that is a Brownian motion. -/
theorem exists_brownian_version (hX : IsPreBrownianReal X P) : ∃ B : ℝ≥0 → Ω → ℝ, IsBrownianReal B P ∧ ∀ t, X t =ᵐ[P] B t := by
  have := hX.isGaussianProcess.isProbabilityMeasure
  let B : ℝ≥0 → Ω → ℝ := fun t ω => limUnder atTop fun n => X (dyad n t) ω
  have hg : ∀ᵐ ω ∂P, (Continuous fun t => B t ω) ∧ ∀ t, Tendsto (fun n => X (dyad n t) ω) atTop (𝓝 (B t ω)) := by
    filter_upwards [small_cells_ae hX] with ω hω
    obtain ⟨g, hc, hl⟩ := hω.exists_limit
    have e : (fun t => B t ω) = g := funext fun t => (hl t).limUnder_eq
    exact ⟨e ▸ hc, fun t => by rw [show B t ω = g t from congrFun e t]; exact hl t⟩
  have hv : ∀ t, X t =ᵐ[P] B t := by
    intro t
    let E : ℕ → Set Ω := fun n => {ω | (9 / 10 : ℝ) ^ n ≤ |X (dyad n t) ω - X t ω|}
    have hE : ∀ n, P (E n) ≤ ENNReal.ofReal (fourth * (2500 / 6561 : ℝ) ^ n) := by
      intro n
      refine (tail_le hX _ _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hd : dist (dyad n t) t ≤ 1 / 2 ^ n := by
        have h1 := sub_dyad_le n t
        have h2 := dyad_le n t
        rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h2)), ← NNReal.coe_sub h2]
        exact_mod_cast h1
      have h1 : (2500 / 6561 : ℝ) ^ n = (1 / 2 ^ n) ^ 2 / ((9 / 10 : ℝ) ^ n) ^ 4 := by
        rw [← pow_mul, mul_comm n 4, pow_mul, one_div, ← inv_pow, ← pow_mul, mul_comm n 2, pow_mul, ← div_pow]
        norm_num
      rw [h1, ← mul_div_assoc]
      have := fourth_nonneg
      gcongr
    have hs : Summable fun n : ℕ => fourth * (2500 / 6561 : ℝ) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum : ∑' n, P (E n) ≠ ∞ := ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hE)
    filter_upwards [ae_eventually_notMem hsum, hg] with ω h1 h2
    have h3 : Tendsto (fun n => X (dyad n t) ω - X t ω) atTop (𝓝 0) :=
      squeeze_zero_norm' (h1.mono fun n hn => (not_le.1 hn).le)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have h4 : Tendsto (fun n => X (dyad n t) ω) atTop (𝓝 (X t ω)) := by
      simpa using h3.add_const (X t ω)
    exact tendsto_nhds_unique h4 (h2.2 t)
  exact ⟨B, ⟨hX.congr hv, hg.mono fun ω h => h.1⟩, hv⟩

end Tail

/-- KD-X1. A Brownian motion with continuous paths exists; here every path is continuous and every time value measurable. -/
theorem exists_brownian : ∃ (P : Measure (ℝ≥0 → ℝ)) (B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ), IsProbabilityMeasure P ∧ IsBrownianReal B P ∧
    (∀ t, Measurable (B t)) ∧ ∀ ω, Continuous fun t => B t ω := by
  let P : Measure (ℝ≥0 → ℝ) := projectiveLimit BrownianReal.projectiveFamily BrownianReal.isProjectiveMeasureFamily_projectiveFamily
  have hP : IsProjectiveLimit P BrownianReal.projectiveFamily := isProjectiveLimit_projectiveLimit _
  have hX : IsPreBrownianReal (fun t (ω : ℝ≥0 → ℝ) => ω t) P := ⟨fun I => ⟨by fun_prop, hP I⟩⟩
  obtain ⟨B, hB, -⟩ := exists_brownian_version hX
  obtain ⟨B', h1, h2, h3⟩ := exists_continuous_version hB.aemeasurable hB.cont
  exact ⟨P, B', hB.isGaussianProcess.isProbabilityMeasure,
    ⟨hB.toIsPreBrownianReal.congr fun t => h3.mono fun ω h => (h t).symm, .of_forall h2⟩, h1, h2⟩

/-- Auxiliary: composing with a measure-preserving map keeps a Brownian motion. -/
theorem IsBrownianReal.comp_preserving {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {φ : Ω' → Ω} (hφ : MeasurePreserving φ P' P) :
    IsBrownianReal (fun t ω => B t (φ ω)) P' where
  hasLaw I := (hB.hasLaw I).comp hφ.hasLaw
  cont := hφ.quasiMeasurePreserving.ae hB.cont

theorem continuous_cint {f : ℝ≥0 → ℝ} (hf : Continuous f) : Continuous (cint f) :=
  (intervalIntegral.continuous_primitive (fun _ _ => (hf.comp continuous_real_toNNReal).intervalIntegrable _ _) 0).comp
    NNReal.continuous_coe

/-- KD-X2. The whole model exists, for all real parameters and every joint law of the initial state and the initial output. -/
theorem exists_relay (lam Sig Pi G : ℝ) (ν : Measure (ℝ × ℝ)) [hν : IsProbabilityMeasure ν] :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (s₀ r₀ : Ω → ℝ) (Wp Ws s Z r : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ Relay lam Sig Pi G P s₀ r₀ Wp Ws s Z r ∧
      IndepFun (fun ω t => Wp t ω) (fun ω t => Ws t ω) P ∧
      IndepFun (fun ω => (s₀ ω, r₀ ω)) (fun ω => (fun t => Wp t ω, fun t => Ws t ω)) P ∧
      Measurable s₀ ∧ Measurable r₀ ∧ P.map (fun ω => (s₀ ω, r₀ ω)) = ν := by
  obtain ⟨Q, B, hQ, hB, hm, hc⟩ := exists_brownian
  let P : Measure ((ℝ × ℝ) × ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ))) := ν.prod (Q.prod Q)
  let Wp : ℝ≥0 → (ℝ × ℝ) × ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) → ℝ := fun t ω => B t ω.2.1
  let Ws : ℝ≥0 → (ℝ × ℝ) × ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) → ℝ := fun t ω => B t ω.2.2
  let s : ℝ≥0 → (ℝ × ℝ) × ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) → ℝ := fun t ω => mild lam ω.1.1 (fun u => √(2 * Sig) * Wp u ω) t
  let Z : ℝ≥0 → (ℝ × ℝ) × ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) → ℝ := fun t ω => cint (fun u => s u ω) t + (√Pi)⁻¹ * Ws t ω
  let r : ℝ≥0 → (ℝ × ℝ) × ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) → ℝ := fun t ω => mild (lam + G) ω.1.2 (fun u => G * Z u ω) t
  have hBm : Measurable fun (ω : ℝ≥0 → ℝ) t => B t ω := Measurable.of_eval hm
  have hcp : ∀ ω, Continuous fun t => Wp t ω := fun ω => hc _
  have hcs : ∀ ω, Continuous fun t => Ws t ω := fun ω => hc _
  have hs : ∀ ω, IsSol lam ω.1.1 (fun u => √(2 * Sig) * Wp u ω) (fun t => s t ω) := fun ω =>
    mild_isSol (continuous_const.mul (hcp ω))
  have hZ : ∀ ω, Continuous fun t => Z t ω := fun ω =>
    (continuous_cint (hs ω).cont).add (continuous_const.mul (hcs ω))
  have hr : ∀ ω, IsSol (lam + G) ω.1.2 (fun u => G * Z u ω) (fun t => r t ω) := fun ω =>
    mild_isSol (continuous_const.mul (hZ ω))
  have m2 : MeasurePreserving (Prod.snd : (ℝ × ℝ) × ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) → _) P (Q.prod Q) := measurePreserving_snd
  have i1 : IndepFun (fun ω : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) => fun t => B t ω.1) (fun ω => fun t => B t ω.2) (Q.prod Q) :=
    indepFun_prod hBm hBm
  refine ⟨_, inferInstance, P, fun ω => ω.1.1, fun ω => ω.1.2, Wp, Ws, s, Z, r, inferInstance,
    ⟨IsBrownianReal.comp_preserving hB (measurePreserving_fst.comp m2),
      IsBrownianReal.comp_preserving hB (measurePreserving_snd.comp m2),
      .of_forall fun ω => ⟨(hs ω).cont, (hs ω).eqn⟩, .of_forall fun ω t => rfl,
      .of_forall fun ω => ⟨(hr ω).cont, fun t => by rw [(hr ω).eqn t]; ring⟩⟩, ?_, ?_, by fun_prop, by fun_prop, ?_⟩
  · have b1 : Measurable fun (ω : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) t => B t ω.1 := hBm.comp measurable_fst
    have b2 : Measurable fun (ω : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) t => B t ω.2 := hBm.comp measurable_snd
    have i2 := (indepFun_iff_map_prod_eq_prod_map_map b1.aemeasurable b2.aemeasurable).1 i1
    have e1 : P.map (fun ω => (fun t => Wp t ω, fun t => Ws t ω))
        = (Q.prod Q).map fun ω => (fun t => B t ω.1, fun t => B t ω.2) := by
      rw [← m2.map_eq, Measure.map_map (b1.prodMk b2) measurable_snd]
      rfl
    have e2 : P.map (fun ω t => Wp t ω) = (Q.prod Q).map fun ω t => B t ω.1 := by
      rw [← m2.map_eq, Measure.map_map b1 measurable_snd]
      rfl
    have e3 : P.map (fun ω t => Ws t ω) = (Q.prod Q).map fun ω t => B t ω.2 := by
      rw [← m2.map_eq, Measure.map_map b2 measurable_snd]
      rfl
    have w1 : Measurable fun ω t => Wp t ω := b1.comp measurable_snd
    have w2 : Measurable fun ω t => Ws t ω := b2.comp measurable_snd
    rw [indepFun_iff_map_prod_eq_prod_map_map w1.aemeasurable w2.aemeasurable, e1, e2, e3, i2]
  · exact indepFun_prod (X := fun p : ℝ × ℝ => (p.1, p.2))
      (Y := fun ω : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) => (fun t => B t ω.1, fun t => B t ω.2)) (by fun_prop)
      ((hBm.comp measurable_fst).prodMk (hBm.comp measurable_snd))
  · exact measurePreserving_fst.map_eq

end RLT.KF001D
