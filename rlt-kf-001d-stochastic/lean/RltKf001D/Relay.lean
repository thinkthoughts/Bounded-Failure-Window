/-
RLT-KF-001D: the hidden Ornstein-Uhlenbeck state, the integrated observation, the constant-gain filter, and Proposition 3.1.
The variance formula and the floor are the accepted 001B definitions, imported. Row identifiers: REGISTRATION.md;
premises: MODEL_CORRESPONDENCE.md.
-/
import RltKf001D.Law
import RltKf001C.Envelope

namespace RLT.KF001D

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

/-- The model of MODEL_CORRESPONDENCE.md, section 2, in integrated form: `Wp` drives the hidden state `s`, `Ws` enters the
integrated observation `Z`, and `r` is the output of the filter with constant gain `G`. Independence is a separate hypothesis. -/
structure Relay {Ω : Type*} [mΩ : MeasurableSpace Ω] (lam Sig Pi G : ℝ) (P : Measure Ω) (s₀ r₀ : Ω → ℝ)
    (Wp Ws s Z r : ℝ≥0 → Ω → ℝ) : Prop where
  processNoise : IsBrownianReal Wp P
  sensoryNoise : IsBrownianReal Ws P
  state : ∀ᵐ ω ∂P, (Continuous fun t => s t ω) ∧
    ∀ t, s t ω = s₀ ω - lam * cint (fun u => s u ω) t + √(2 * Sig) * Wp t ω
  observation : ∀ᵐ ω ∂P, ∀ t, Z t ω = cint (fun u => s u ω) t + (√Pi)⁻¹ * Ws t ω
  filter : ∀ᵐ ω ∂P, (Continuous fun t => r t ω) ∧
    ∀ t, r t ω = r₀ ω - lam * cint (fun u => r u ω) t + G * (Z t ω - cint (fun u => r u ω) t)

/-! ### The filter as a function of the observation -/

/-- KD-W3. The filter output at `t` depends on the integrated observation only through its values on `[0, t]`. -/
theorem filter_causal {lam G r₀ : ℝ} {z z' r r' : ℝ≥0 → ℝ} (hz : Continuous z) (hz' : Continuous z')
    (hr : Continuous r) (hr' : Continuous r') (h : ∀ t, r t = r₀ - lam * cint r t + G * (z t - cint r t))
    (h' : ∀ t, r' t = r₀ - lam * cint r' t + G * (z' t - cint r' t)) {t : ℝ≥0} (e : ∀ u ≤ t, z u = z' u) : r t = r' t := by
  have a1 : IsSol (lam + G) r₀ (fun u => G * z u) r := ⟨hr, fun u => by rw [h u]; ring⟩
  have a2 : IsSol (lam + G) r₀ (fun u => G * z' u) r' := ⟨hr', fun u => by rw [h' u]; ring⟩
  rw [a1.eq_mild (by fun_prop), a2.eq_mild (by fun_prop)]
  exact mild_congr fun u hu => by rw [e u hu]

/-! ### The error equation -/

section Error
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {lam Sig Pi G : ℝ} {s₀ r₀ : Ω → ℝ} {Wp Ws s Z r : ℝ≥0 → Ω → ℝ}

theorem cint_sub {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g) (t : ℝ≥0) :
    cint (fun u => f u - g u) t = cint f t - cint g t :=
  intervalIntegral.integral_sub ((hf.comp continuous_real_toNNReal).intervalIntegrable _ _)
    ((hg.comp continuous_real_toNNReal).intervalIntegrable _ _)

/-- KD-E1. The error `r - s` solves the relay equation with rate `λ + G`. -/
theorem error_equation (h : Relay lam Sig Pi G P s₀ r₀ Wp Ws s Z r) :
    ∀ᵐ ω ∂P, IsSol (lam + G) (r₀ ω - s₀ ω) (fun t => errorNoise Sig Pi G Wp Ws t ω) (fun t => r t ω - s t ω) := by
  filter_upwards [h.state, h.observation, h.filter] with ω h1 h2 h3
  refine ⟨h3.1.sub h1.1, fun t => ?_⟩
  rw [cint_sub h3.1 h1.1, h3.2 t, h2 t, errorNoise]
  linear_combination -(h1.2 t)

/-- KD-E2. The printed signs: `-Wp` is again a Brownian motion, independent of `Ws` when `Wp` is, and with it the error
equation is `x(t) = x₀ - (λ + G) ∫ x + G (1/√Π) Ws(t) + √(2Σ) W(t)`. -/
theorem error_equation_printed (h : Relay lam Sig Pi G P s₀ r₀ Wp Ws s Z r)
    (hi : IndepFun (fun ω t => Wp t ω) (fun ω t => Ws t ω) P) :
    ∃ W : ℝ≥0 → Ω → ℝ, IsBrownianReal W P ∧ IndepFun (fun ω t => W t ω) (fun ω t => Ws t ω) P ∧
      ∀ᵐ ω ∂P, IsSol (lam + G) (r₀ ω - s₀ ω) (fun t => G * ((√Pi)⁻¹ * Ws t ω) + √(2 * Sig) * W t ω) (fun t => r t ω - s t ω) := by
  refine ⟨-Wp, h.processNoise.neg, ?_, ?_⟩
  · exact hi.comp (φ := fun (m : ℝ≥0 → ℝ) t => -m t) (ψ := id) (by fun_prop) measurable_id
  · filter_upwards [error_equation h] with ω hω
    have : (fun t => G * ((√Pi)⁻¹ * Ws t ω) + √(2 * Sig) * (-Wp) t ω) = fun t => errorNoise Sig Pi G Wp Ws t ω := by
      funext t
      have hn : (-Wp) t ω = -(Wp t ω) := rfl
      rw [errorNoise, hn]
      ring
    rw [this]
    exact hω

end Error

/-! ### The combined noise -/

section Noise
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {V W : ℝ≥0 → Ω → ℝ}

theorem brownian_memLp (hW : IsPreBrownianReal W P) (t : ℝ≥0) : MemLp (W t) 2 P :=
  (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp (by norm_num)

theorem brownian_cov (hW : IsPreBrownianReal W P) (s t : ℝ≥0) : ∫ ω, W s ω * W t ω ∂P = (min s t : ℝ≥0) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have h := hW.covariance_eval s t
  rw [covariance_eq_sub (brownian_memLp hW s) (brownian_memLp hW t), hW.integral_eval, zero_mul, sub_zero] at h
  exact h

/-- KD-N1. Covariance of `g V + c W` when the cross-covariance of `V` and `W` is `ρ min(s, t)`. -/
theorem driving_of_cross (hV : IsBrownianReal V P) (hW : IsBrownianReal W P) (g c ρ : ℝ)
    (hx : ∀ s t, ∫ ω, V s ω * W t ω ∂P = ρ * (min s t : ℝ≥0)) :
    Driving (g ^ 2 + c ^ 2 + 2 * ρ * g * c) (fun t ω => g * V t ω + c * W t ω) P where
  memLp t := ((brownian_memLp hV.toIsPreBrownianReal t).const_mul g).add ((brownian_memLp hW.toIsPreBrownianReal t).const_mul c)
  mean t := by
    rw [integral_add ((hV.integrable_eval t).const_mul g) ((hW.integrable_eval t).const_mul c), integral_const_mul,
      integral_const_mul, hV.integral_eval, hW.integral_eval]
    ring
  cov s t := by
    have mV := brownian_memLp hV.toIsPreBrownianReal
    have mW := brownian_memLp hW.toIsPreBrownianReal
    have i1 : Integrable (fun ω => g ^ 2 * (V s ω * V t ω)) P := ((mV s).integrable_mul (mV t)).const_mul _
    have i2 : Integrable (fun ω => c ^ 2 * (W s ω * W t ω)) P := ((mW s).integrable_mul (mW t)).const_mul _
    have i3 : Integrable (fun ω => g * c * (V s ω * W t ω)) P := ((mV s).integrable_mul (mW t)).const_mul _
    have i4 : Integrable (fun ω => g * c * (V t ω * W s ω)) P := ((mV t).integrable_mul (mW s)).const_mul _
    have e : ∫ ω, (g * V s ω + c * W s ω) * (g * V t ω + c * W t ω) ∂P
        = ∫ ω, (g ^ 2 * (V s ω * V t ω) + c ^ 2 * (W s ω * W t ω)) + (g * c * (V s ω * W t ω) + g * c * (V t ω * W s ω)) ∂P :=
      integral_congr_ae (.of_forall fun ω => by simp only; ring)
    have a1 := integral_add (i1.add i2) (i3.add i4)
    simp only [Pi.add_apply] at a1
    rw [e, a1, integral_add i1 i2, integral_add i3 i4]
    simp only [integral_const_mul]
    rw [brownian_cov hV.toIsPreBrownianReal, brownian_cov hW.toIsPreBrownianReal, hx, hx, min_comm t s]
    ring
  cont := by
    filter_upwards [hV.cont, hW.cont] with ω h1 h2
    fun_prop

theorem cross_of_indep (hV : IsPreBrownianReal V P) (hW : IsPreBrownianReal W P)
    (hi : IndepFun (fun ω t => V t ω) (fun ω t => W t ω) P) (s t : ℝ≥0) : ∫ ω, V s ω * W t ω ∂P = 0 := by
  have h : IndepFun (V s) (W t) P :=
    hi.comp (φ := fun m : ℝ≥0 → ℝ => m s) (ψ := fun m : ℝ≥0 → ℝ => m t) (measurable_pi_apply s) (measurable_pi_apply t)
  have := h.integral_fun_mul_eq_mul_integral (hV.aemeasurable s).aestronglyMeasurable (hW.aemeasurable t).aestronglyMeasurable
  rw [this, hV.integral_eval, zero_mul]

/-- The combination of two independent Brownian motions is a Gaussian process. -/
theorem gaussian_of_indep (hV : IsPreBrownianReal V P) (hW : IsPreBrownianReal W P)
    (hi : IndepFun (fun ω t => V t ω) (fun ω t => W t ω) P) (g c : ℝ) :
    IsGaussianProcess (fun t ω => g * V t ω + c * W t ω) P where
  hasGaussianLaw I := by
    have h1 := (hV.isGaussianProcess.smul fun _ => g).hasGaussianLaw I
    have h2 := (hW.isGaussianProcess.smul fun _ => c).hasGaussianLaw I
    have h3 : IndepFun (fun ω => I.restrict fun t => g • V t ω) (fun ω => I.restrict fun t => c • W t ω) P :=
      hi.comp (φ := fun m : ℝ≥0 → ℝ => I.restrict fun t => g • m t) (ψ := fun m : ℝ≥0 → ℝ => I.restrict fun t => c • m t)
        (by fun_prop) (by fun_prop)
    exact (h3.hasGaussianLaw h1 h2).add

variable {lam Sig Pi G : ℝ} {s₀ r₀ : Ω → ℝ} {Wp Ws s Z r : ℝ≥0 → Ω → ℝ}

/-- KD-N2. Independent noises: the error noise has covariance `(G²/Π + 2Σ) min(s, t)`. -/
theorem driving_errorNoise (hp : IsBrownianReal Wp P) (hs : IsBrownianReal Ws P) (hSig : 0 ≤ Sig) (hPi : 0 ≤ Pi)
    (hi : IndepFun (fun ω t => Wp t ω) (fun ω t => Ws t ω) P) :
    Driving (G ^ 2 / Pi + 2 * Sig) (errorNoise Sig Pi G Wp Ws) P := by
  have h := driving_of_cross hs hp (G * (√Pi)⁻¹) (-√(2 * Sig)) 0 fun u v => by
    rw [cross_of_indep hs.toIsPreBrownianReal hp.toIsPreBrownianReal hi.symm, zero_mul]
  have e : (G * (√Pi)⁻¹) ^ 2 + (-√(2 * Sig)) ^ 2 + 2 * 0 * (G * (√Pi)⁻¹) * -√(2 * Sig) = G ^ 2 / Pi + 2 * Sig := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hPi, neg_sq, Real.sq_sqrt (by linarith)]
    ring
  rw [e] at h
  exact h

theorem gaussian_errorNoise (hp : IsBrownianReal Wp P) (hs : IsBrownianReal Ws P)
    (hi : IndepFun (fun ω t => Wp t ω) (fun ω t => Ws t ω) P) : IsGaussianProcess (errorNoise Sig Pi G Wp Ws) P :=
  gaussian_of_indep hs.toIsPreBrownianReal hp.toIsPreBrownianReal hi.symm _ _

theorem indep_errorNoise (hi0 : IndepFun (fun ω => (s₀ ω, r₀ ω)) (fun ω => (fun t => Wp t ω, fun t => Ws t ω)) P) :
    IndepFun (fun ω => r₀ ω - s₀ ω) (fun ω t => errorNoise Sig Pi G Wp Ws t ω) P :=
  hi0.comp (φ := fun p : ℝ × ℝ => p.2 - p.1)
    (ψ := fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) => fun t => G * (√Pi)⁻¹ * p.2 t + -√(2 * Sig) * p.1 t) (by fun_prop) (by fun_prop)

end Noise

/-! ### Proposition 3.1 -/

/-- KD-F1. `D/(2a)` with `a = λ + G`, `D = G²/Π + 2Σ` is the accepted variance formula. -/
theorem half_ratio_eq_variance (lam Sig Pi G : ℝ) :
    (G ^ 2 / Pi + 2 * Sig) / (2 * (lam + G)) = KF001.variance lam Sig Pi G := by
  rw [KF001.variance, mul_comm (2 : ℝ) (lam + G), ← div_div, div_right_comm, mul_comm (2 : ℝ) Pi, ← div_div]
  ring

section Main
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {lam Sig Pi G : ℝ} {s₀ r₀ : Ω → ℝ} {Wp Ws s Z r : ℝ≥0 → Ω → ℝ}

/-- KD-V2 for the filter: the finite-time error variance. Only square-integrability of the initial error is assumed. -/
theorem error_variance (h : Relay lam Sig Pi G P s₀ r₀ Wp Ws s Z r) (hSig : 0 ≤ Sig) (hPi : 0 ≤ Pi) (ha : lam + G ≠ 0)
    (hi : IndepFun (fun ω t => Wp t ω) (fun ω t => Ws t ω) P)
    (hi0 : IndepFun (fun ω => (s₀ ω, r₀ ω)) (fun ω => (fun t => Wp t ω, fun t => Ws t ω)) P)
    (h0 : MemLp (fun ω => r₀ ω - s₀ ω) 2 P) (t : ℝ≥0) :
    Var[fun ω => r t ω - s t ω; P] = Real.exp (-2 * (lam + G) * t) * Var[fun ω => r₀ ω - s₀ ω; P]
      + (1 - Real.exp (-2 * (lam + G) * t)) * KF001.variance lam Sig Pi G := by
  have := h.processNoise.isGaussianProcess.isProbabilityMeasure
  have hD := driving_errorNoise (G := G) h.processNoise h.sensoryNoise hSig hPi hi
  have hu : ∀ u, ∫ ω, (r₀ ω - s₀ ω) * errorNoise Sig Pi G Wp Ws u ω ∂P = 0 := fun u => by
    have hj : IndepFun (fun ω => r₀ ω - s₀ ω) (errorNoise Sig Pi G Wp Ws u) P :=
      (indep_errorNoise (Sig := Sig) (Pi := Pi) (G := G) hi0).comp (φ := id) (ψ := fun m : ℝ≥0 → ℝ => m u) measurable_id
        (measurable_pi_apply u)
    rw [hj.integral_fun_mul_eq_mul_integral h0.aestronglyMeasurable (hD.memLp u).aestronglyMeasurable, hD.mean, mul_zero]
  have e := variance_solution (x := fun t ω => r t ω - s t ω) hD ha h0 hu (error_equation h) t
  rw [e, ouVar, ← half_ratio_eq_variance]
  ring

/-- KD-F2. **Proposition 3.1.** For the constant-gain filter of a hidden Ornstein-Uhlenbeck state, the law of the error is the
same at all times iff it is `N(0, σ²)`, with `σ² = (Σ + G²/(2Π)) / (λ + G)`. -/
theorem proposition_3_1 (h : Relay lam Sig Pi G P s₀ r₀ Wp Ws s Z r) (hl : 0 < lam) (hSig : 0 < Sig) (hPi : 0 < Pi) (hG : 0 ≤ G)
    (hi : IndepFun (fun ω t => Wp t ω) (fun ω t => Ws t ω) P)
    (hi0 : IndepFun (fun ω => (s₀ ω, r₀ ω)) (fun ω => (fun t => Wp t ω, fun t => Ws t ω)) P)
    (h0 : AEMeasurable (fun ω => r₀ ω - s₀ ω) P) :
    (∀ t, P.map (fun ω => r t ω - s t ω) = P.map (fun ω => r₀ ω - s₀ ω)) ↔
      P.map (fun ω => r₀ ω - s₀ ω) = gaussianReal 0 (KF001.variance lam Sig Pi G).toNNReal := by
  have := h.processNoise.isGaussianProcess.isProbabilityMeasure
  have ha : 0 < lam + G := by linarith
  have hD0 : 0 ≤ G ^ 2 / Pi + 2 * Sig := by positivity
  have hD := driving_errorNoise (G := G) h.processNoise h.sensoryNoise hSig.le hPi.le hi
  have hg := gaussian_errorNoise (Sig := Sig) (Pi := Pi) (G := G) h.processNoise h.sensoryNoise hi
  have hj := indep_errorNoise (Sig := Sig) (Pi := Pi) (G := G) hi0
  rw [← half_ratio_eq_variance]
  exact ⟨fun hs => stationary_unique (x := fun t ω => r t ω - s t ω) hD hg ha hD0 h0 hj (error_equation h) hs,
    fun hs t => stationary_exists (x := fun t ω => r t ω - s t ω) hD hg ha hD0 h0 hj (error_equation h) hs t⟩

/-- KD-F2, the number: when the law of the error is constant in time, its variance is the printed formula at every time. -/
theorem stationary_variance (h : Relay lam Sig Pi G P s₀ r₀ Wp Ws s Z r) (hl : 0 < lam) (hSig : 0 < Sig) (hPi : 0 < Pi)
    (hG : 0 ≤ G) (hi : IndepFun (fun ω t => Wp t ω) (fun ω t => Ws t ω) P)
    (hi0 : IndepFun (fun ω => (s₀ ω, r₀ ω)) (fun ω => (fun t => Wp t ω, fun t => Ws t ω)) P)
    (h0 : AEMeasurable (fun ω => r₀ ω - s₀ ω) P)
    (hs : ∀ t, P.map (fun ω => r t ω - s t ω) = P.map (fun ω => r₀ ω - s₀ ω)) (t : ℝ≥0) :
    Var[fun ω => r t ω - s t ω; P] = KF001.variance lam Sig Pi G := by
  have := h.processNoise.isGaussianProcess.isProbabilityMeasure
  have hD := driving_errorNoise (G := G) h.processNoise h.sensoryNoise hSig.le hPi.le hi
  have hm : AEMeasurable (fun ω => r t ω - s t ω) P :=
    aemeasurable_solution (x := fun t ω => r t ω - s t ω) hD h0 (error_equation h) t
  have hv : 0 ≤ KF001.variance lam Sig Pi G := by
    rw [KF001.variance]
    positivity
  rw [← variance_id_map hm, hs t, (proposition_3_1 h hl hSig hPi hG hi hi0 h0).1 hs, variance_id_gaussianReal,
    Real.coe_toNNReal _ hv]

/-- KD-V3 for the filter: from every square-integrable initial error the variance converges to the printed formula. -/
theorem tendsto_error_variance (h : Relay lam Sig Pi G P s₀ r₀ Wp Ws s Z r) (hSig : 0 ≤ Sig) (hPi : 0 ≤ Pi) (ha : 0 < lam + G)
    (hi : IndepFun (fun ω t => Wp t ω) (fun ω t => Ws t ω) P)
    (hi0 : IndepFun (fun ω => (s₀ ω, r₀ ω)) (fun ω => (fun t => Wp t ω, fun t => Ws t ω)) P)
    (h0 : MemLp (fun ω => r₀ ω - s₀ ω) 2 P) :
    Tendsto (fun t => Var[fun ω => r t ω - s t ω; P]) atTop (𝓝 (KF001.variance lam Sig Pi G)) := by
  simp only [error_variance h hSig hPi ha.ne' hi hi0 h0]
  have h1 := tendsto_exp_neg (a := 2 * (lam + G)) (by linarith)
  have := (h1.mul_const Var[fun ω => r₀ ω - s₀ ω; P]).add ((h1.const_sub 1).mul_const (KF001.variance lam Sig Pi G))
  simp only [zero_mul, sub_zero, one_mul, zero_add] at this
  refine this.congr fun t => ?_
  simp only [neg_mul]

/-- KD-F3. Without correction, `dx = -λx dt + √(2Σ) dW`: the stationary law is `N(0, F)` with the floor `F = Σ/λ`. -/
theorem uncorrected_floor {W x : ℝ≥0 → Ω → ℝ} {x₀ : Ω → ℝ} (hW : IsBrownianReal W P) (hl : 0 < lam) (hSig : 0 < Sig)
    (h0 : AEMeasurable x₀ P) (hi : IndepFun x₀ (fun ω t => W t ω) P)
    (hx : ∀ᵐ ω ∂P, IsSol lam (x₀ ω) (fun t => √(2 * Sig) * W t ω) (fun t => x t ω)) :
    (∀ t, P.map (x t) = P.map x₀) ↔ P.map x₀ = gaussianReal 0 (KF001.floorVar lam Sig).toNNReal := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hD : Driving (2 * Sig) (fun t ω => √(2 * Sig) * W t ω) P := by
    have h := driving_of_cross hW hW (√(2 * Sig)) 0 1 fun u v => by rw [brownian_cov hW.toIsPreBrownianReal, one_mul]
    simp only [zero_mul, add_zero, mul_zero] at h
    rwa [zero_pow two_ne_zero, add_zero, Real.sq_sqrt (by linarith)] at h
  have hg : IsGaussianProcess (fun t ω => √(2 * Sig) * W t ω) P := hW.isGaussianProcess.smul fun _ => √(2 * Sig)
  have hj : IndepFun x₀ (fun ω t => √(2 * Sig) * W t ω) P :=
    hi.comp (φ := id) (ψ := fun (m : ℝ≥0 → ℝ) t => √(2 * Sig) * m t) measurable_id (by fun_prop)
  have e : KF001.floorVar lam Sig = 2 * Sig / (2 * lam) := by
    rw [KF001.floorVar, mul_div_mul_left _ _ two_ne_zero]
  rw [e]
  exact ⟨fun hs => stationary_unique hD hg hl (by linarith) h0 hj hx hs,
    fun hs t => stationary_exists hD hg hl (by linarith) h0 hj hx hs t⟩

/-- KD-F6. The stationary error variance is `F · 𝒱(ν, q)` on the accepted 001B surface. -/
theorem stationary_variance_normal_form (h : Relay lam Sig Pi G P s₀ r₀ Wp Ws s Z r) (hl : 0 < lam) (hSig : 0 < Sig)
    (hPi : 0 < Pi) (hG : 0 ≤ G) (hi : IndepFun (fun ω t => Wp t ω) (fun ω t => Ws t ω) P)
    (hi0 : IndepFun (fun ω => (s₀ ω, r₀ ω)) (fun ω => (fun t => Wp t ω, fun t => Ws t ω)) P)
    (h0 : AEMeasurable (fun ω => r₀ ω - s₀ ω) P)
    (hs : ∀ t, P.map (fun ω => r t ω - s t ω) = P.map (fun ω => r₀ ω - s₀ ω)) (t : ℝ≥0) :
    Var[fun ω => r t ω - s t ω; P]
      = KF001.floorVar lam Sig * KF001.V (KF001.nu lam Sig Pi) (KF001.q lam Sig Pi G) := by
  rw [stationary_variance h hl hSig hPi hG hi hi0 h0 hs, KF001.variance_eq_floor_mul_V hl hSig hPi hG]

/-- KD-F6, second part. At the gain `G⋆` of 001C the stationary error variance is `σ⋆²`. That `G⋆` is optimal among filters is
outside this file. -/
theorem stationary_variance_gStar (h : Relay lam Sig Pi (KF001C.gStar lam Sig Pi) P s₀ r₀ Wp Ws s Z r) (hl : 0 < lam)
    (hSig : 0 < Sig) (hPi : 0 < Pi) (hi : IndepFun (fun ω t => Wp t ω) (fun ω t => Ws t ω) P)
    (hi0 : IndepFun (fun ω => (s₀ ω, r₀ ω)) (fun ω => (fun t => Wp t ω, fun t => Ws t ω)) P)
    (h0 : AEMeasurable (fun ω => r₀ ω - s₀ ω) P)
    (hs : ∀ t, P.map (fun ω => r t ω - s t ω) = P.map (fun ω => r₀ ω - s₀ ω)) (t : ℝ≥0) :
    Var[fun ω => r t ω - s t ω; P] = KF001C.sigStar lam Sig Pi := by
  rw [stationary_variance h hl hSig hPi (KF001C.gStar_pos hl hSig hPi).le hi hi0 h0 hs, KF001C.variance_gStar hl hSig hPi]

end Main

/-! ### The two printed limits -/

/-- KD-F4. If `G → 0` and `G²/Π → 0` as `Π → 0`, the stationary variance tends to the floor. -/
theorem tendsto_variance_floor {lam Sig : ℝ} {G : ℝ → ℝ} (hl : 0 < lam) (h1 : Tendsto G (𝓝[>] 0) (𝓝 0))
    (h2 : Tendsto (fun p => G p ^ 2 / p) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun p => KF001.variance lam Sig p (G p)) (𝓝[>] 0) (𝓝 (KF001.floorVar lam Sig)) := by
  have h3 := ((h2.div_const 2).const_add Sig).div (h1.const_add lam) (by simpa using hl.ne')
  simp only [zero_div, add_zero] at h3
  refine h3.congr fun p => ?_
  rw [KF001.variance, mul_comm (2 : ℝ) p, ← div_div]
  rfl

/-- KD-F5. If `G → G∞ > 0` as `Π → ∞`, the stationary variance tends to `H = Σ/(λ + G∞)`, and `H < F`. -/
theorem tendsto_variance_high {lam Sig Ginf : ℝ} {G : ℝ → ℝ} (hl : 0 < lam) (hSig : 0 < Sig) (hG : 0 < Ginf)
    (h1 : Tendsto G atTop (𝓝 Ginf)) :
    Tendsto (fun p => KF001.variance lam Sig p (G p)) atTop (𝓝 (Sig / (lam + Ginf))) ∧
      Sig / (lam + Ginf) < KF001.floorVar lam Sig := by
  constructor
  · have h2 : Tendsto (fun p => G p ^ 2 / (2 * p)) atTop (𝓝 0) :=
      (h1.pow 2).div_atTop (tendsto_id.const_mul_atTop two_pos)
    have h3 := (h2.const_add Sig).div (h1.const_add lam) (by positivity)
    rw [add_zero] at h3
    exact h3
  · exact div_lt_div_of_pos_left hSig hl (by linarith)

end RLT.KF001D
