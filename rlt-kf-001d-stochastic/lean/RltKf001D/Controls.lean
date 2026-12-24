/-
RLT-KF-001D controls: refutations of altered statements. Each uses a model whose existence is proved, so nothing is assumed.
Identifiers: REGISTRATION.md section 5.
-/
import RltKf001D.Existence

namespace RLT.KF001D.Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

/-- "`f λ Σ Π G` is the stationary error variance of the constant-gain filter": the claim of Proposition 3.1 for a formula `f`. -/
def IsStationaryVariance (f : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (lam Sig Pi G : ℝ) (s₀ r₀ : Ω → ℝ) (Wp Ws s Z r : ℝ≥0 → Ω → ℝ),
    0 < lam → 0 < Sig → 0 < Pi → 0 ≤ G → Relay lam Sig Pi G P s₀ r₀ Wp Ws s Z r →
    IndepFun (fun ω t => Wp t ω) (fun ω t => Ws t ω) P →
    IndepFun (fun ω => (s₀ ω, r₀ ω)) (fun ω => (fun t => Wp t ω, fun t => Ws t ω)) P →
    AEMeasurable (fun ω => r₀ ω - s₀ ω) P →
    (∀ t, P.map (fun ω => r t ω - s t ω) = P.map (fun ω => r₀ ω - s₀ ω)) →
    ∀ t, Var[fun ω => r t ω - s t ω; P] = f lam Sig Pi G

theorem variance_zero_fun {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) : Var[fun _ : Ω => (0 : ℝ); P] = 0 := by
  rw [variance_of_integral_eq_zero aemeasurable_const (by simp)]
  simp

/-- PC-D1. The printed formula satisfies the claim. -/
theorem pcD1_printed : IsStationaryVariance KF001.variance :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl hS hP hG h hi hi0 h0 hs t => stationary_variance h hl hS hP hG hi hi0 h0 hs t

/-- PC-D2. For all admissible parameters a filter with a stationary error exists, so the claim has instances. -/
theorem pcD2_stationary_exists {lam Sig Pi G : ℝ} (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) (hG : 0 ≤ G) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (s₀ r₀ : Ω → ℝ) (Wp Ws s Z r : ℝ≥0 → Ω → ℝ),
      Relay lam Sig Pi G P s₀ r₀ Wp Ws s Z r ∧ IndepFun (fun ω t => Wp t ω) (fun ω t => Ws t ω) P ∧
      IndepFun (fun ω => (s₀ ω, r₀ ω)) (fun ω => (fun t => Wp t ω, fun t => Ws t ω)) P ∧
      AEMeasurable (fun ω => r₀ ω - s₀ ω) P ∧
      ∀ t, P.map (fun ω => r t ω - s t ω) = P.map (fun ω => r₀ ω - s₀ ω) := by
  let g := gaussianReal 0 (KF001.variance lam Sig Pi G).toNNReal
  have hm : Measurable fun x : ℝ => ((0 : ℝ), x) := by fun_prop
  obtain ⟨Ω, mΩ, P, s₀, r₀, Wp, Ws, s, Z, r, hPr, h, hi, hi0, m1, m2, hν⟩ := exists_relay lam Sig Pi G (g.map fun x => (0, x))
  have hx : AEMeasurable (fun ω => r₀ ω - s₀ ω) P := (m2.sub m1).aemeasurable
  refine ⟨Ω, mΩ, P, s₀, r₀, Wp, Ws, s, Z, r, h, hi, hi0, hx, (proposition_3_1 h hl hS hP hG hi hi0 hx).2 ?_⟩
  have e : P.map (fun ω => r₀ ω - s₀ ω) = (P.map fun ω => (s₀ ω, r₀ ω)).map fun p => p.2 - p.1 := by
    rw [Measure.map_map (by fun_prop) (m1.prodMk m2)]
    rfl
  rw [e, hν, Measure.map_map (by fun_prop) hm]
  have : ((fun p : ℝ × ℝ => p.2 - p.1) ∘ fun x => (0, x)) = id := by
    funext x
    simp
  rw [this, Measure.map_id]

/-- A formula that differs from the printed one at one admissible point fails the claim. -/
theorem not_stationaryVariance {f : ℝ → ℝ → ℝ → ℝ → ℝ} {lam Sig Pi G : ℝ} (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi)
    (hG : 0 ≤ G) (hne : f lam Sig Pi G ≠ KF001.variance lam Sig Pi G) : ¬ IsStationaryVariance f := fun hf => by
  obtain ⟨Ω, mΩ, P, s₀, r₀, Wp, Ws, s, Z, r, h, hi, hi0, hx, hs⟩ := pcD2_stationary_exists hl hS hP hG
  exact hne ((hf Ω mΩ P lam Sig Pi G s₀ r₀ Wp Ws s Z r hl hS hP hG h hi hi0 hx hs 0).symm.trans
    (stationary_variance h hl hS hP hG hi hi0 hx hs 0))

/-- NC-D01. Without independence of the two noises Proposition 3.1 fails: one Brownian motion in both places cancels in the
error, which then has variance 0 where the formula gives 1/2. -/
theorem ncD01_correlated : ¬ ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (lam Sig Pi G : ℝ) (s₀ r₀ : Ω → ℝ)
    (Wp Ws s Z r : ℝ≥0 → Ω → ℝ), 0 < lam → 0 < Sig → 0 < Pi → 0 ≤ G → Relay lam Sig Pi G P s₀ r₀ Wp Ws s Z r →
    IndepFun (fun ω => (s₀ ω, r₀ ω)) (fun ω => (fun t => Wp t ω, fun t => Ws t ω)) P →
    AEMeasurable (fun ω => r₀ ω - s₀ ω) P →
    (∀ t, P.map (fun ω => r t ω - s t ω) = P.map (fun ω => r₀ ω - s₀ ω)) →
    ∀ t, Var[fun ω => r t ω - s t ω; P] = KF001.variance lam Sig Pi G := fun hall => by
  obtain ⟨Q, B, hQ, hB, hm, hc⟩ := exists_brownian
  let s : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω => mild 1 0 (fun u => √(2 * (1 / 2)) * B u ω) t
  let Z : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω => cint (fun u => s u ω) t + (√1)⁻¹ * B t ω
  let r : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω => mild (1 + 1) 0 (fun u => 1 * Z u ω) t
  have hs : ∀ ω, IsSol 1 0 (fun u => √(2 * (1 / 2)) * B u ω) (fun t => s t ω) := fun ω =>
    mild_isSol (continuous_const.mul (hc ω))
  have hr : ∀ ω, IsSol (1 + 1) 0 (fun u => 1 * Z u ω) (fun t => r t ω) := fun ω =>
    mild_isSol (continuous_const.mul ((continuous_cint (hs ω).cont).add (continuous_const.mul (hc ω))))
  have h : Relay 1 (1 / 2) 1 1 Q (fun _ => 0) (fun _ => 0) B B s Z r :=
    ⟨hB, hB, .of_forall fun ω => ⟨(hs ω).cont, (hs ω).eqn⟩, .of_forall fun ω t => rfl,
      .of_forall fun ω => ⟨(hr ω).cont, fun t => by rw [(hr ω).eqn t]; ring⟩⟩
  have h0 : ∀ t, (fun ω => r t ω - s t ω) =ᵐ[Q] fun _ => (0 : ℝ) := fun t => by
    filter_upwards [error_equation h] with ω hω
    have e : (fun t => errorNoise (1 / 2) 1 1 B B t ω) = fun _ => 0 := by
      funext u
      simp [errorNoise]
    rw [e] at hω
    rw [hω.eq_mild continuous_const, mild, wint]
    simp
  have := hall _ inferInstance Q 1 (1 / 2) 1 1 _ _ B B s Z r one_pos (by norm_num) one_pos zero_le_one h
    (indepFun_const_left _ _) aemeasurable_const (fun t => by rw [Measure.map_congr (h0 t)]; simp) 0
  rw [variance_congr (h0 0), variance_zero_fun] at this
  norm_num [KF001.variance] at this

/-- NC-D02. `D/a`, without the factor two. -/
theorem ncD02_factor_two : ¬ IsStationaryVariance fun lam Sig Pi G => (G ^ 2 / Pi + 2 * Sig) / (lam + G) :=
  not_stationaryVariance (lam := 1) (Sig := 1) (Pi := 1) (G := 0) one_pos one_pos one_pos le_rfl (by norm_num [KF001.variance])

/-- NC-D02. Process intensity `Σ` in place of `2Σ`. -/
theorem ncD02_process_intensity : ¬ IsStationaryVariance fun lam Sig Pi G => (G ^ 2 / Pi + Sig) / (2 * (lam + G)) :=
  not_stationaryVariance (lam := 1) (Sig := 1) (Pi := 1) (G := 0) one_pos one_pos one_pos le_rfl (by norm_num [KF001.variance])

/-- NC-D03. The gain enters the noise once instead of squared. -/
theorem ncD03_gain : ¬ IsStationaryVariance fun lam Sig Pi G => (G / Pi + 2 * Sig) / (2 * (lam + G)) :=
  not_stationaryVariance (lam := 1) (Sig := 1) (Pi := 1) (G := 2) one_pos one_pos one_pos zero_le_two
    (by norm_num [KF001.variance])

/-- NC-D03. Sensory intensity `Π` in place of `1/Π`. -/
theorem ncD03_precision : ¬ IsStationaryVariance fun lam Sig Pi G => (G ^ 2 * Pi + 2 * Sig) / (2 * (lam + G)) :=
  not_stationaryVariance (lam := 1) (Sig := 1) (Pi := 2) (G := 1) one_pos one_pos two_pos zero_le_one
    (by norm_num [KF001.variance])

/-- NC-D05. The variance at a finite time is not the stationary value for every initial error. -/
theorem ncD05_not_yet_stationary : ¬ ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (lam Sig Pi G : ℝ) (s₀ r₀ : Ω → ℝ)
    (Wp Ws s Z r : ℝ≥0 → Ω → ℝ), 0 < lam → 0 < Sig → 0 < Pi → 0 ≤ G → Relay lam Sig Pi G P s₀ r₀ Wp Ws s Z r →
    IndepFun (fun ω t => Wp t ω) (fun ω t => Ws t ω) P →
    IndepFun (fun ω => (s₀ ω, r₀ ω)) (fun ω => (fun t => Wp t ω, fun t => Ws t ω)) P →
    MemLp (fun ω => r₀ ω - s₀ ω) 2 P → ∀ t, Var[fun ω => r t ω - s t ω; P] = KF001.variance lam Sig Pi G := fun hall => by
  obtain ⟨Ω, mΩ, P, s₀, r₀, Wp, Ws, s, Z, r, hP, h, hi, hi0, m1, m2, hν⟩ := exists_relay 1 1 1 0 (Measure.dirac (0, 0))
  have h00 : (fun ω => r₀ ω - s₀ ω) =ᵐ[P] fun _ => 0 := by
    have : ∀ᵐ p ∂P.map (fun ω => (s₀ ω, r₀ ω)), p = (0, 0) := by rw [hν]; simp
    filter_upwards [ae_of_ae_map (m1.prodMk m2).aemeasurable this] with ω hω
    have h1 := congrArg Prod.fst hω
    have h2 := congrArg Prod.snd hω
    simp only at h1 h2
    rw [h1, h2, sub_zero]
  have hL : MemLp (fun ω => r₀ ω - s₀ ω) 2 P := (memLp_const 0).ae_eq h00.symm
  have e1 := hall Ω mΩ P 1 1 1 0 s₀ r₀ Wp Ws s Z r one_pos one_pos one_pos le_rfl h hi hi0 hL 1
  have e2 := error_variance h zero_le_one zero_le_one (by norm_num) hi hi0 hL 1
  rw [e1, variance_congr h00, variance_zero_fun] at e2
  norm_num [KF001.variance] at e2
  linarith [Real.exp_pos (-2)]

/-- NC-D05. The initial variance does not drop out at a finite time. -/
theorem ncD05_initial_dropped : ¬ ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (lam Sig Pi G : ℝ) (s₀ r₀ : Ω → ℝ)
    (Wp Ws s Z r : ℝ≥0 → Ω → ℝ), 0 < lam → 0 < Sig → 0 < Pi → 0 ≤ G → Relay lam Sig Pi G P s₀ r₀ Wp Ws s Z r →
    IndepFun (fun ω t => Wp t ω) (fun ω t => Ws t ω) P →
    IndepFun (fun ω => (s₀ ω, r₀ ω)) (fun ω => (fun t => Wp t ω, fun t => Ws t ω)) P →
    MemLp (fun ω => r₀ ω - s₀ ω) 2 P → ∀ t : ℝ≥0, Var[fun ω => r t ω - s t ω; P]
      = (1 - Real.exp (-2 * (lam + G) * t)) * KF001.variance lam Sig Pi G := fun hall => by
  have hm : Measurable fun x : ℝ => ((0 : ℝ), x) := by fun_prop
  obtain ⟨Ω, mΩ, P, s₀, r₀, Wp, Ws, s, Z, r, hP, h, hi, hi0, m1, m2, hν⟩ :=
    exists_relay 1 1 1 0 ((gaussianReal 0 1).map fun x => (0, x))
  have hl : P.map (fun ω => r₀ ω - s₀ ω) = gaussianReal 0 1 := by
    have e : P.map (fun ω => r₀ ω - s₀ ω) = (P.map fun ω => (s₀ ω, r₀ ω)).map fun p => p.2 - p.1 := by
      rw [Measure.map_map (by fun_prop) (m1.prodMk m2)]
      rfl
    have e2 : ((fun p : ℝ × ℝ => p.2 - p.1) ∘ fun x => (0, x)) = id := by
      funext x
      simp
    rw [e, hν, Measure.map_map (by fun_prop) hm, e2, Measure.map_id]
  have hx : AEMeasurable (fun ω => r₀ ω - s₀ ω) P := (m2.sub m1).aemeasurable
  have hL : MemLp (fun ω => r₀ ω - s₀ ω) 2 P := by
    have h1 : MemLp id 2 (P.map fun ω => r₀ ω - s₀ ω) := by
      rw [hl]
      exact memLp_id_gaussianReal 2
    exact h1.comp_of_map hx
  have hv : Var[fun ω => r₀ ω - s₀ ω; P] = 1 := by
    rw [← variance_id_map hx, hl, variance_id_gaussianReal]
    rfl
  have e1 := hall Ω mΩ P 1 1 1 0 s₀ r₀ Wp Ws s Z r one_pos one_pos one_pos le_rfl h hi hi0 hL 1
  have e2 := error_variance h zero_le_one zero_le_one (by norm_num) hi hi0 hL 1
  rw [e1, hv] at e2
  have := Real.exp_pos (-2 * (1 + 0) * ((1 : ℝ≥0) : ℝ))
  linarith

/-- NC-D06. The finite-time variance needs an initial value uncorrelated with the noise: `x₀ = B(1)` breaks it at `t = 1`. -/
theorem ncD06_correlated_start : ¬ ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (a D : ℝ) (M : ℝ≥0 → Ω → ℝ)
    (x₀ : Ω → ℝ) (x : ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P → 0 < a → Driving D M P → MemLp x₀ 2 P →
    (∀ᵐ ω ∂P, IsSol a (x₀ ω) (fun u => M u ω) (fun u => x u ω)) →
    ∀ t : ℝ≥0, Var[x t; P] = Real.exp (-2 * a * t) * Var[x₀; P] + ouVar a D t := fun hall => by
  obtain ⟨Q, B, hQ, hB, hm, hc⟩ := exists_brownian
  have hB' := hB.toIsPreBrownianReal
  have hD : Driving 1 B Q :=
    ⟨brownian_memLp hB', hB'.integral_eval, fun s t => by rw [brownian_cov hB', one_mul], hB.cont⟩
  let x : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω => mild 1 (B 1 ω) (fun u => B u ω) t
  have hx : ∀ᵐ ω ∂Q, IsSol 1 (B 1 ω) (fun u => B u ω) (fun u => x u ω) := .of_forall fun ω => mild_isSol (hc ω)
  have e1 := hall _ inferInstance Q 1 1 B (B 1) x hQ one_pos hD (hD.memLp 1) hx 1
  have hn := memLp_noisePart (a := 1) hD 1
  have hcov : cov[fun ω => Real.exp (-1 * ((1 : ℝ≥0) : ℝ)) * B 1 ω, fun ω => noisePart 1 (fun u => B u ω) 1; Q]
      = Real.exp (-1) * (1 - Real.exp (-1)) := by
    rw [covariance_const_mul_left, covariance_eq_sub (hD.memLp 1) hn, integral_noisePart hD]
    have := integral_noise_mul_noisePart (a := 1) hD one_ne_zero (le_refl 1)
    simp only [Pi.mul_apply, this]
    simp
  have e2 : Var[x 1; Q] = Real.exp (-2 * 1 * ((1 : ℝ≥0) : ℝ)) * Var[B 1; Q] + ouVar 1 1 1
      + 2 * (Real.exp (-1) * (1 - Real.exp (-1))) := by
    rw [show x 1 = (fun ω => Real.exp (-1 * ((1 : ℝ≥0) : ℝ)) * B 1 ω) + fun ω => noisePart 1 (fun u => B u ω) 1 from rfl,
      variance_add ((hD.memLp 1).const_mul _) hn, hcov, variance_const_mul,
      variance_of_integral_eq_zero hn.aestronglyMeasurable.aemeasurable (integral_noisePart hD 1),
      ← integral_noisePart_sq hD one_ne_zero 1, ← Real.exp_natCast_mul]
    simp
    ring
  rw [e1] at e2
  have h1 : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  have h2 := Real.exp_pos (-1)
  nlinarith

/-- The mean square of the difference quotient of a Brownian motion is `1/h`. -/
theorem quotient_sq {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (t h : ℝ≥0) (hh : 0 < h) : ∫ ω, ((B (t + h) ω - B t ω) / h) ^ 2 ∂P = 1 / h := by
  have hD : ∀ u, MemLp (B u) 2 P := brownian_memLp hB
  have i1 : Integrable (fun ω => B (t + h) ω * B (t + h) ω) P := (hD _).integrable_mul (hD _)
  have i2 : Integrable (fun ω => 2 * (B t ω * B (t + h) ω)) P := ((hD _).integrable_mul (hD _)).const_mul 2
  have i3 : Integrable (fun ω => B t ω * B t ω) P := (hD _).integrable_mul (hD _)
  have e : ∫ ω, ((B (t + h) ω - B t ω) / h) ^ 2 ∂P
      = ∫ ω, ((h : ℝ) ^ 2)⁻¹ * (B (t + h) ω * B (t + h) ω - 2 * (B t ω * B (t + h) ω) + B t ω * B t ω) ∂P :=
    integral_congr_ae (.of_forall fun ω => by simp only; field_simp; ring)
  have a1 := integral_add (i1.sub i2) i3
  simp only [Pi.sub_apply] at a1
  rw [e, integral_const_mul, a1, integral_sub i1 i2, integral_const_mul, brownian_cov hB, brownian_cov hB,
    brownian_cov hB, min_self, min_self, min_eq_left le_self_add]
  push_cast
  have : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp
  ring

/-- NC-D07. White noise has no value at a time: the difference quotients of a Brownian motion have no limit in mean square. -/
theorem ncD07_no_pointwise_value {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (t : ℝ≥0) : ¬ ∃ Y : Ω → ℝ, MemLp Y 2 P ∧
      Tendsto (fun n : ℕ => ∫ ω, ((B (t + 1 / (n + 1)) ω - B t ω) / ((1 / (n + 1) : ℝ≥0) : ℝ) - Y ω) ^ 2 ∂P) atTop (𝓝 0) := by
  rintro ⟨Y, hY, hl⟩
  have hb : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) ≤ 2 * 1 + 2 * ∫ ω, Y ω ^ 2 ∂P := by
    filter_upwards [hl.eventually (ge_mem_nhds zero_lt_one)] with n hn
    have hq := quotient_sq hB t (1 / (n + 1)) (by positivity)
    have m1 : MemLp (fun ω => (B (t + 1 / (n + 1)) ω - B t ω) / ((1 / (n + 1) : ℝ≥0) : ℝ)) 2 P := by
      have := ((brownian_memLp hB (t + 1 / (n + 1))).sub (brownian_memLp hB t)).mul_const (((1 / (n + 1) : ℝ≥0) : ℝ)⁻¹)
      simpa only [div_eq_mul_inv, Pi.sub_apply] using this
    have i1 : Integrable (fun ω => 2 * ((B (t + 1 / (n + 1)) ω - B t ω) / ((1 / (n + 1) : ℝ≥0) : ℝ) - Y ω) ^ 2) P :=
      (m1.sub hY).integrable_sq.const_mul 2
    have i2 : Integrable (fun ω => 2 * Y ω ^ 2) P := hY.integrable_sq.const_mul 2
    have hle := integral_mono m1.integrable_sq (i1.add i2) fun ω => by
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg ((B (t + 1 / (n + 1)) ω - B t ω) / ((1 / (n + 1) : ℝ≥0) : ℝ) - 2 * Y ω)]
    have a1 := integral_add i1 i2
    simp only [Pi.add_apply] at hle
    rw [hq, a1, integral_const_mul, integral_const_mul] at hle
    have e : (1 : ℝ) / ((1 / (n + 1) : ℝ≥0) : ℝ) = n + 1 := by
      push_cast
      field_simp
    rw [e] at hle
    linarith
  obtain ⟨n, hn, hn'⟩ := (hb.and (eventually_ge_atTop ⌈2 * 1 + 2 * ∫ ω, Y ω ^ 2 ∂P⌉₊)).exists
  have := Nat.ceil_le.1 hn'
  linarith

/-- NC-D08. An ordinary observation noise, jointly measurable with bounded second moment, cannot integrate to a Brownian
covariance: its integral over `[0, h]` has second moment at most `C h²`. -/
theorem ncD08_ordinary_noise {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [hP : IsProbabilityMeasure P]
    {ξ : ℝ → Ω → ℝ} {C : ℝ} (hm : Measurable (Function.uncurry ξ)) (hL : ∀ u, MemLp (ξ u) 2 P)
    (hC : ∀ u, ∫ ω, ξ u ω ^ 2 ∂P ≤ C) :
    ¬ ∀ s t : ℝ≥0, ∫ ω, (∫ u in (0 : ℝ)..s, ξ u ω) * (∫ u in (0 : ℝ)..t, ξ u ω) ∂P = (min s t : ℝ≥0) := by
  intro hall
  have hC0 : 0 ≤ C := (integral_nonneg fun ω => sq_nonneg _).trans (hC 0)
  have hbound : ∀ h : ℝ≥0, 0 < h → (h : ℝ) ≤ h * (C * h) := by
    intro h hh
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh
    have hsq : Integrable (fun p : ℝ × Ω => ξ p.1 p.2 ^ 2) ((volume.restrict (Ioc 0 (h : ℝ))).prod P) := by
      have hm2 : Measurable fun p : ℝ × Ω => ξ p.1 p.2 ^ 2 := hm.pow_const 2
      rw [integrable_prod_iff hm2.aestronglyMeasurable]
      refine ⟨.of_forall fun u => (hL u).integrable_sq, ?_⟩
      refine Integrable.mono' (integrable_const C) ?_ (.of_forall fun u => ?_)
      · exact (hm2.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      · rw [Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
        simpa using hC u
    have hL2 : MemLp (fun p : ℝ × Ω => ξ p.1 p.2) 2 ((volume.restrict (Ioc 0 (h : ℝ))).prod P) :=
      (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hsq
    have hi : Integrable (fun p : ℝ × Ω => ξ p.1 p.2) ((volume.restrict (Ioc 0 (h : ℝ))).prod P) := hL2.integrable (by norm_num)
    have hcs : ∀ᵐ ω ∂P, (∫ u in (0 : ℝ)..h, ξ u ω) * (∫ u in (0 : ℝ)..h, ξ u ω) ≤ h * ∫ u in Ioc (0 : ℝ) h, ξ u ω ^ 2 := by
      filter_upwards [hi.prod_left_ae, hsq.prod_left_ae] with ω h1 h2
      rw [intervalIntegral.integral_of_le hh'.le]
      set I := ∫ u in Ioc (0 : ℝ) h, ξ u ω with hI
      have hn : 0 ≤ ∫ u in Ioc (0 : ℝ) h, (ξ u ω - I / h) ^ 2 := integral_nonneg fun u => sq_nonneg _
      have i2 : IntegrableOn (fun u => 2 * (I / h) * ξ u ω) (Ioc 0 (h : ℝ)) := h1.const_mul _
      have e : ∫ u in Ioc (0 : ℝ) h, (ξ u ω - I / h) ^ 2
          = (∫ u in Ioc (0 : ℝ) h, ξ u ω ^ 2) - 2 * (I / h) * I + (I / h) ^ 2 * h := by
        have e0 : ∫ u in Ioc (0 : ℝ) h, (ξ u ω - I / h) ^ 2
            = ∫ u in Ioc (0 : ℝ) h, ξ u ω ^ 2 - 2 * (I / h) * ξ u ω + (I / h) ^ 2 :=
          integral_congr_ae (.of_forall fun u => by simp only; ring)
        have a1 := integral_add (h2.sub i2) (integrable_const ((I / (h : ℝ)) ^ 2))
        simp only [Pi.sub_apply] at a1
        rw [e0, a1, integral_sub h2 i2, integral_const_mul, ← hI]
        simp
        ring
      rw [e] at hn
      field_simp at hn
      nlinarith
    have hswap : ∫ ω, (∫ u in Ioc (0 : ℝ) h, ξ u ω ^ 2) ∂P = ∫ u in Ioc (0 : ℝ) h, ∫ ω, ξ u ω ^ 2 ∂P :=
      (integral_integral_swap (f := fun (u : ℝ) ω => ξ u ω ^ 2) hsq).symm
    have hle : ∫ u in Ioc (0 : ℝ) h, ∫ ω, ξ u ω ^ 2 ∂P ≤ C * h := by
      have := integral_mono hsq.integral_prod_left (integrable_const C) (fun u => hC u)
      simpa [mul_comm] using this
    have h1 := integral_mono_of_nonneg (.of_forall fun ω => mul_self_nonneg _) (hsq.integral_prod_right.const_mul (h : ℝ)) hcs
    rw [hall h h, min_self, integral_const_mul, hswap] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hle hh'.le)
  have h1 := hbound (1 / (2 * (C.toNNReal + 1))) (by positivity)
  push_cast at h1
  rw [Real.coe_toNNReal _ hC0] at h1
  have h2 : (0 : ℝ) < 1 / (2 * (C + 1)) := by positivity
  have h3 : C * (1 / (2 * (C + 1))) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  nlinarith

end RLT.KF001D.Controls
