/-
RLT-KF-004, part 2: spectral densities, uniqueness and density of trigonometric families, and the passage from integral
inequalities to pointwise ones (KE-H1, KE-H2, KE-S3). Real functions only: `cos + sin` replaces the complex exponential.
-/
import RltKf004.Gauss

namespace RLT.KF004

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

theorem SignalDensity.admissible {S : ℝ → ℝ} (h : SignalDensity S) : Admissible S where
  meas := h.meas
  nonneg := h.nonneg
  even := h.even
  integrable := by
    refine h.integrable.mono (h.meas.div (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (h.nonneg ω) (by positivity)), Real.norm_of_nonneg (h.nonneg ω)]
    exact div_le_self (h.nonneg ω) (by nlinarith [sq_nonneg ω])

theorem admissible_const {c : ℝ} (hc : 0 ≤ c) : Admissible fun _ => c where
  meas := measurable_const
  nonneg _ := hc
  even _ := rfl
  integrable := by simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul c

theorem integral_spec {S : ℝ → ℝ} (hm : Measurable S) (h0 : ∀ ω, 0 ≤ S ω) (f : ℝ → ℝ) :
    ∫ ω, f ω ∂spec S = ∫ ω, S ω / (2 * Real.pi) * f ω := by
  rw [spec, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (h0 ω) (by positivity))]

theorem integrable_spec {S : ℝ → ℝ} (hm : Measurable S) (h0 : ∀ ω, 0 ≤ S ω) {f : ℝ → ℝ} :
    Integrable f (spec S) ↔ Integrable fun ω => S ω / (2 * Real.pi) * f ω := by
  rw [spec, integrable_withDensity_iff_integrable_smul' (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Eventually.of_forall fun ω => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (h0 ω) (by positivity))]

theorem spec_ac (S : ℝ → ℝ) : spec S ≪ volume := withDensity_absolutelyContinuous _ _

theorem memLp_spec {S : ℝ → ℝ} (hm : Measurable S) (h0 : ∀ ω, 0 ≤ S ω) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (spec S)) :
    MemLp f 2 (spec S) ↔ Integrable fun ω => S ω / (2 * Real.pi) * f ω ^ 2 := by
  rw [memLp_two_iff_integrable_sq hf, integrable_spec hm h0]

theorem isFiniteMeasure_spec {S : ℝ → ℝ} (h : SignalDensity S) : IsFiniteMeasure (spec S) := by
  have := (h.integrable.div_const (2 * Real.pi)).lintegral_lt_top
  exact ⟨by rwa [spec, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]⟩

theorem charFun_part {g : ℝ → ℝ} (hm : Measurable g) (hg : Integrable g) (t : ℝ) :
    charFun (volume.withDensity fun ω => ENNReal.ofReal (g ω)) t
      = ((∫ ω, max (g ω) 0 * Real.cos (t * ω) : ℝ) : ℂ) + ((∫ ω, max (g ω) 0 * Real.sin (t * ω) : ℝ) : ℂ) * Complex.I := by
  have i1 : Integrable fun ω => max (g ω) 0 * Real.cos (t * ω) :=
    hg.pos_part.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun ω => Real.abs_cos_le_one _)
  have i2 : Integrable fun ω => max (g ω) 0 * Real.sin (t * ω) :=
    hg.pos_part.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun ω => Real.abs_sin_le_one _)
  have e : ∀ ω : ℝ, (ENNReal.ofReal (g ω)).toReal • Complex.exp (t * ω * Complex.I)
      = ((max (g ω) 0 * Real.cos (t * ω) : ℝ) : ℂ) + ((max (g ω) 0 * Real.sin (t * ω) : ℝ) : ℂ) * Complex.I := fun ω => by
    rw [ENNReal.toReal_ofReal', Complex.real_smul, ← Complex.ofReal_mul, Complex.exp_mul_I]
    push_cast
    ring
  have h1 : charFun (volume.withDensity fun ω => ENNReal.ofReal (g ω)) t
      = ∫ ω : ℝ, (ENNReal.ofReal (g ω)).toReal • Complex.exp (t * ω * Complex.I) := by
    rw [charFun_apply_real]
    exact integral_withDensity_eq_integral_toReal_smul (hm.ennreal_ofReal) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _
  have h2 : ∫ ω : ℝ, (((max (g ω) 0 * Real.cos (t * ω) : ℝ) : ℂ) + ((max (g ω) 0 * Real.sin (t * ω) : ℝ) : ℂ) * Complex.I)
      = (∫ ω : ℝ, ((max (g ω) 0 * Real.cos (t * ω) : ℝ) : ℂ)) + ∫ ω : ℝ, ((max (g ω) 0 * Real.sin (t * ω) : ℝ) : ℂ) * Complex.I :=
    integral_add (i1.ofReal (𝕜 := ℂ)) ((i2.ofReal (𝕜 := ℂ)).mul_const _)
  rw [h1, integral_congr_ae (Eventually.of_forall e), h2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]

/-- KE-H1. An integrable function whose cosine and sine transforms vanish is zero almost everywhere. -/
theorem ae_zero_of_cas {c : ℝ → ℝ} (hc : Integrable c) (h : ∀ a, ∫ ω, c ω * cas a ω = 0) : c =ᵐ[volume] 0 := by
  have ic : ∀ a, Integrable fun ω => c ω * Real.cos (a * ω) := fun a =>
    hc.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun ω => by simpa using Real.abs_cos_le_one _)
  have is : ∀ a, Integrable fun ω => c ω * Real.sin (a * ω) := fun a =>
    hc.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun ω => by simpa using Real.abs_sin_le_one _)
  have e1 : ∀ a, (∫ ω, c ω * Real.cos (a * ω)) + (∫ ω, c ω * Real.sin (a * ω)) = 0 := fun a => by
    rw [← h a, ← integral_add (ic a) (is a)]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [cas]; ring)
  have e2 : ∀ a, (∫ ω, c ω * Real.cos (a * ω)) - (∫ ω, c ω * Real.sin (a * ω)) = 0 := fun a => by
    rw [← h (-a), ← integral_sub (ic a) (is a)]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [cas, neg_mul, Real.cos_neg, Real.sin_neg]; ring)
  have h1 : ∀ a, ∫ ω, c ω * Real.cos (a * ω) = 0 := fun a => by linarith [e1 a, e2 a]
  have h2 : ∀ a, ∫ ω, c ω * Real.sin (a * ω) = 0 := fun a => by linarith [e1 a, e2 a]
  -- the positive and the negative part have the same characteristic function
  set c' := hc.1.mk c
  have hcc : c =ᵐ[volume] c' := hc.1.ae_eq_mk
  have hm' : Measurable c' := hc.1.stronglyMeasurable_mk.measurable
  have hc' : Integrable c' := hc.congr hcc
  have hfin : ∀ {g : ℝ → ℝ}, Integrable g → IsFiniteMeasure (volume.withDensity fun ω => ENNReal.ofReal (g ω)) := fun hg =>
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hg.lintegral_lt_top⟩
  have f1 := hfin hc'
  have f2 := hfin hc'.neg
  have key : volume.withDensity (fun ω => ENNReal.ofReal (c' ω)) = volume.withDensity (fun ω => ENNReal.ofReal ((-c') ω)) := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_part hm' hc', charFun_part hm'.neg hc'.neg]
    have g1 : ∫ ω, c' ω * Real.cos (t * ω) = 0 := by
      rw [← h1 t]; exact integral_congr_ae (hcc.mono fun ω hω => by simp only [hω])
    have g2 : ∫ ω, c' ω * Real.sin (t * ω) = 0 := by
      rw [← h2 t]; exact integral_congr_ae (hcc.mono fun ω hω => by simp only [hω])
    have split : ∀ q : ℝ → ℝ, Measurable q → (∀ x, |q x| ≤ 1) → ∫ ω, c' ω * q ω = 0 →
        ∫ ω, max (c' ω) 0 * q ω = ∫ ω, max ((-c') ω) 0 * q ω := fun q hq hq1 h0 => by
      have b : ∀ {g : ℝ → ℝ}, Integrable g → Integrable fun ω => max (g ω) 0 * q ω := fun hg =>
        hg.pos_part.mul_bdd (c := 1) hq.aestronglyMeasurable (Eventually.of_forall hq1)
      rw [← sub_eq_zero, ← integral_sub (b hc') (b hc'.neg)]
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_)) h0
      simp only [Pi.neg_apply]
      rw [← sub_mul, max_zero_sub_eq_self]
    rw [split _ (by fun_prop) (fun x => Real.abs_cos_le_one _) g1, split _ (by fun_prop) (fun x => Real.abs_sin_le_one _) g2]
  have := (withDensity_eq_iff (by fun_prop) (by fun_prop) hc'.lintegral_lt_top.ne).1 key
  filter_upwards [this, hcc] with ω h3 h4
  rw [h4, Pi.zero_apply]
  rcases le_total (c' ω) 0 with h5 | h5
  · rw [ENNReal.ofReal_of_nonpos h5, eq_comm, ENNReal.ofReal_eq_zero, Pi.neg_apply] at h3
    linarith
  · rw [ENNReal.ofReal_of_nonpos (p := (-c') ω) (by simpa using h5), ENNReal.ofReal_eq_zero] at h3
    linarith

/-- KE-H2. The functions `φ(ω) (cos aω + sin aω)` have dense span in `L²(w dω)` when `φ` vanishes almost nowhere. -/
theorem dense_cas {w φ : ℝ → ℝ} (hw : Measurable w) (hw0 : ∀ ω, 0 ≤ w ω) (hφ : MemLp φ 2 (spec w)) (hφ0 : ∀ᵐ ω, φ ω ≠ 0)
    {f : ℝ → ℝ} (hf : MemLp f 2 (spec w)) : Near (spec w) (fun a ω => cas a ω * φ ω) f := by
  have hb : ∀ a ω, |cas a ω| ≤ 2 := fun a ω => by
    refine (abs_add_le _ _).trans ?_
    linarith [Real.abs_cos_le_one (a * ω), Real.abs_sin_le_one (a * ω)]
  have hcm : ∀ a, Measurable (cas a) := fun a => by unfold cas; fun_prop
  have hX : ∀ a, MemLp (fun ω => cas a ω * φ ω) 2 (spec w) := fun a =>
    hφ.of_le_mul (c := 2) ((hcm a).aestronglyMeasurable.mul hφ.aestronglyMeasurable) (Eventually.of_forall fun ω => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb a ω) (norm_nonneg _))
  refine near_of_orth hX hf fun A hA h => ?_
  have hi : Integrable (fun ω => w ω / (2 * Real.pi) * (A ω * φ ω)) := (integrable_spec hw hw0).1 (hA.integrable_mul hφ)
  have h0 := ae_zero_of_cas hi fun a => by
    rw [← h a, integral_spec hw hw0]
    exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
  rw [integral_spec hw hw0]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h0, hφ0] with ω h1 h2
  simp only [Pi.zero_apply] at h1 ⊢
  have : w ω / (2 * Real.pi) * A ω = 0 := by
    rcases mul_eq_zero.1 h1 with h3 | h3
    · rw [h3, zero_mul]
    · rw [(mul_eq_zero.1 h3).resolve_right h2, mul_zero]
  rw [← mul_assoc, this, zero_mul]

theorem hdens_nonneg {Ss S : ℝ → ℝ} (h1 : ∀ ω, 0 ≤ Ss ω) (h2 : ∀ ω, 0 ≤ S ω) (ω : ℝ) : 0 ≤ hdens Ss S ω :=
  div_nonneg (mul_nonneg (h1 ω) (h2 ω)) (add_nonneg (h1 ω) (h2 ω))

theorem hdens_le {Ss S : ℝ → ℝ} (h1 : ∀ ω, 0 ≤ Ss ω) (h2 : ∀ ω, 0 ≤ S ω) (ω : ℝ) : hdens Ss S ω ≤ Ss ω := by
  rcases (add_nonneg (h1 ω) (h2 ω)).eq_or_lt with h | h
  · rw [hdens, ← h, div_zero]; exact h1 ω
  · rw [hdens, div_le_iff₀ h]
    nlinarith [mul_nonneg (h1 ω) (h1 ω)]

/-- The monotone map of the printed proof: `x ↦ a x / (a + x)` is strictly increasing on `[0, ∞)` for `a > 0`. -/
theorem hmap_lt {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hxy : x < y) : a * x / (a + x) < a * y / (a + y) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos (mul_pos ha ha) (sub_pos.2 hxy)]

/-- KE-S3. If `∫ p² h₂ ≤ ∫ p² h₁` for all trigonometric polynomials `p`, then `S₂ ≤ S₁` almost everywhere where `S_s > 0`. -/
theorem ae_le_of_trig {Ss S₁ S₂ : ℝ → ℝ} (hs : SignalDensity Ss) (m₁ : Measurable S₁) (m₂ : Measurable S₂) (p₁ : ∀ ω, 0 ≤ S₁ ω)
    (p₂ : ∀ ω, 0 ≤ S₂ ω)
    (h : ∀ c : ℝ →₀ ℝ, ∫ ω, comb cas c ω ^ 2 ∂spec (hdens Ss S₂) ≤ ∫ ω, comb cas c ω ^ 2 ∂spec (hdens Ss S₁)) :
    ∀ᵐ ω, 0 < Ss ω → S₂ ω ≤ S₁ ω := by
  have hfin := isFiniteMeasure_spec hs
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have mh : ∀ {S : ℝ → ℝ}, Measurable S → Measurable (hdens Ss S) := fun hS => (hs.meas.mul hS).div (hs.meas.add hS)
  set B : Set ℝ := {ω | S₁ ω < S₂ ω}
  have hB : MeasurableSet B := measurableSet_lt m₁ m₂
  set f : ℝ → ℝ := B.indicator 1
  have hfm : Measurable f := measurable_one.indicator hB
  have hf01 : ∀ ω, f ω ^ 2 = f ω := fun ω => by by_cases hω : ω ∈ B <;> simp [f, hω]
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω
  have hf1 : ∀ ω, f ω ≤ 1 := fun ω => indicator_le_self' (fun _ _ => zero_le_one) ω
  have hfL : MemLp f 2 (spec Ss) := MemLp.of_bound hfm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (hf0 ω)]; exact hf1 ω)
  have hcm : ∀ a, Measurable (cas a) := fun a => by unfold cas; fun_prop
  have hcL : ∀ a, MemLp (cas a) 2 (spec Ss) := fun a => MemLp.of_bound (hcm a).aestronglyMeasurable 2 (Eventually.of_forall fun ω => by
    refine (abs_add_le _ _).trans ?_
    linarith [Real.abs_cos_le_one (a * ω), Real.abs_sin_le_one (a * ω)])
  have hnear : Near (spec Ss) cas f := by
    have := dense_cas (φ := fun _ => 1) hs.meas hs.nonneg (memLp_const 1) (Eventually.of_forall fun _ => one_ne_zero) hfL
    simpa using this
  -- integrability against a smaller density
  have hint : ∀ {S : ℝ → ℝ}, Measurable S → (∀ ω, 0 ≤ S ω) → ∀ {g : ℝ → ℝ}, MemLp g 2 (spec Ss) →
      Integrable (fun ω => hdens Ss S ω / (2 * Real.pi) * g ω ^ 2) ∧
        ∫ ω, hdens Ss S ω / (2 * Real.pi) * g ω ^ 2 ≤ ∫ ω, g ω ^ 2 ∂spec Ss := by
    intro S hS hS0 g hg
    have i1 := (integrable_spec hs.meas hs.nonneg).1 hg.integrable_sq
    have hle : ∀ ω, hdens Ss S ω / (2 * Real.pi) * g ω ^ 2 ≤ Ss ω / (2 * Real.pi) * g ω ^ 2 := fun ω => by
      have := hdens_le hs.nonneg hS0 ω
      gcongr
    have hnn : ∀ ω, 0 ≤ hdens Ss S ω / (2 * Real.pi) * g ω ^ 2 := fun ω =>
      mul_nonneg (div_nonneg (hdens_nonneg hs.nonneg hS0 ω) hπ.le) (sq_nonneg _)
    have i2 : Integrable (fun ω => hdens Ss S ω / (2 * Real.pi) * g ω ^ 2) := by
      have e : (fun ω => hdens Ss S ω / (2 * Real.pi) * g ω ^ 2)
          = fun ω => (S ω / (Ss ω + S ω)) * (Ss ω / (2 * Real.pi) * g ω ^ 2) := by
        funext ω; simp only [hdens]; ring
      rw [e]
      refine i1.bdd_mul (c := 1) (hS.div (hs.meas.add hS)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (div_nonneg (hS0 ω) (add_nonneg (hs.nonneg ω) (hS0 ω)))]
      exact div_le_one_of_le₀ (by linarith [hs.nonneg ω]) (add_nonneg (hs.nonneg ω) (hS0 ω))
    exact ⟨i2, by rw [integral_spec hs.meas hs.nonneg]; exact integral_mono i2 i1 hle⟩
  set H₁ := ∫ ω, hdens Ss S₁ ω / (2 * Real.pi) * f ω ^ 2
  set H₂ := ∫ ω, hdens Ss S₂ ω / (2 * Real.pi) * f ω ^ 2
  have hH₁ : 0 ≤ H₁ := integral_nonneg fun ω => mul_nonneg (div_nonneg (hdens_nonneg hs.nonneg p₁ ω) hπ.le) (sq_nonneg _)
  -- quantitative passage from a polynomial to the indicator
  have hyoung : ∀ {S : ℝ → ℝ}, Measurable S → (∀ ω, 0 ≤ S ω) → ∀ {g k : ℝ → ℝ}, MemLp g 2 (spec Ss) → MemLp k 2 (spec Ss) → ∀ {δ : ℝ}, 0 < δ →
      ∫ ω, hdens Ss S ω / (2 * Real.pi) * g ω ^ 2 ≤ (1 + δ) * (∫ ω, hdens Ss S ω / (2 * Real.pi) * k ω ^ 2)
        + (1 + 1 / δ) * ∫ ω, (g ω - k ω) ^ 2 ∂spec Ss := by
    intro S hS hS0 g k hg hk δ hδ
    have hd := hg.sub hk
    obtain ⟨j1, -⟩ := hint hS hS0 hg
    obtain ⟨j2, -⟩ := hint hS hS0 hk
    obtain ⟨j3, j4⟩ := hint hS hS0 hd
    have h1 : ∫ ω, hdens Ss S ω / (2 * Real.pi) * g ω ^ 2 ≤ (1 + δ) * (∫ ω, hdens Ss S ω / (2 * Real.pi) * k ω ^ 2)
        + (1 + 1 / δ) * ∫ ω, hdens Ss S ω / (2 * Real.pi) * (g - k) ω ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (j2.const_mul _) (j3.const_mul _)]
      refine integral_mono j1 ((j2.const_mul _).add (j3.const_mul _)) fun ω => ?_
      have hq : 0 ≤ hdens Ss S ω / (2 * Real.pi) := div_nonneg (hdens_nonneg hs.nonneg hS0 ω) hπ.le
      have hy : g ω ^ 2 ≤ (1 + δ) * k ω ^ 2 + (1 + 1 / δ) * (g ω - k ω) ^ 2 := by
        have : (1 + δ) * k ω ^ 2 + (1 + 1 / δ) * (g ω - k ω) ^ 2 - g ω ^ 2 = (δ * k ω - (g ω - k ω)) ^ 2 / δ := by field_simp; ring
        have h5 : 0 ≤ (δ * k ω - (g ω - k ω)) ^ 2 / δ := by positivity
        linarith
      have := mul_le_mul_of_nonneg_left hy hq
      simp only [Pi.sub_apply]
      linarith
    refine h1.trans ?_
    have : 0 ≤ 1 + 1 / δ := by positivity
    simp only [Pi.sub_apply] at j4 ⊢
    gcongr
  have hmain : ∀ δ : ℝ, 0 < δ → H₂ ≤ (1 + δ) ^ 2 * H₁ + δ := by
    intro δ hδ
    set K := (1 + 1 / δ) + (1 + δ) * (1 + 1 / δ)
    have hK : 0 < K := by positivity
    obtain ⟨c, hc⟩ := hnear.2 (δ / K) (by positivity)
    have hp := memLp_comb hcL c
    have h1 := hyoung m₂ p₂ hfL hp hδ
    have h2 := hyoung m₁ p₁ hp hfL hδ
    have h3 := h c
    rw [integral_spec (mh m₂) (hdens_nonneg hs.nonneg p₂), integral_spec (mh m₁) (hdens_nonneg hs.nonneg p₁)] at h3
    have h4 : ∫ ω, (comb cas c ω - f ω) ^ 2 ∂spec Ss = ∫ ω, (f ω - comb cas c ω) ^ 2 ∂spec Ss :=
      integral_congr_ae (Eventually.of_forall fun ω => by ring)
    rw [h4] at h2
    set e := ∫ ω, (f ω - comb cas c ω) ^ 2 ∂spec Ss
    have hKe : K * e ≤ δ := by rw [← le_div_iff₀' hK]; exact hc
    have h1δ : (0 : ℝ) ≤ 1 + δ := by linarith
    calc H₂ ≤ (1 + δ) * ((1 + δ) * H₁ + (1 + 1 / δ) * e) + (1 + 1 / δ) * e := by
          have := mul_le_mul_of_nonneg_left (h3.trans h2) h1δ
          linarith
      _ = (1 + δ) ^ 2 * H₁ + K * e := by simp only [K]; ring
      _ ≤ _ := by linarith
  have hle : H₂ ≤ H₁ := by
    have ht : Tendsto (fun δ : ℝ => (1 + δ) ^ 2 * H₁ + δ) (𝓝[>] 0) (𝓝 ((1 + 0) ^ 2 * H₁ + 0)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun δ hδ => hmain δ hδ)
    simpa using this
  -- the integrand is nonnegative with nonpositive integral
  obtain ⟨j1, -⟩ := hint m₁ p₁ hfL
  obtain ⟨j2, -⟩ := hint m₂ p₂ hfL
  have hdiff : ∀ ω, 0 ≤ hdens Ss S₂ ω / (2 * Real.pi) * f ω ^ 2 - hdens Ss S₁ ω / (2 * Real.pi) * f ω ^ 2 := by
    intro ω
    by_cases hω : ω ∈ B
    · have hlt : S₁ ω < S₂ ω := hω
      have : hdens Ss S₁ ω ≤ hdens Ss S₂ ω := by
        rcases (hs.nonneg ω).eq_or_lt with h0 | h0
        · simp [hdens, ← h0]
        · exact (hmap_lt h0 (p₁ ω) hlt).le
      rw [← sub_mul]
      refine mul_nonneg ?_ (sq_nonneg _)
      rw [← sub_div]
      exact div_nonneg (by linarith) hπ.le
    · simp [f, hω]
  have hz : ∫ ω, (hdens Ss S₂ ω / (2 * Real.pi) * f ω ^ 2 - hdens Ss S₁ ω / (2 * Real.pi) * f ω ^ 2) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hdiff)
    rw [integral_sub j2 j1]
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg hdiff (j2.sub j1)).1 hz
  filter_upwards [hae] with ω hω hpos
  by_contra hcon
  have hlt : S₁ ω < S₂ ω := not_le.1 hcon
  have hB' : ω ∈ B := hlt
  have h1 := hmap_lt hpos (p₁ ω) hlt
  simp only [Pi.zero_apply, f, indicator_of_mem hB', Pi.one_apply, one_pow, mul_one, ← sub_div, div_eq_zero_iff, hπ.ne', or_false,
    hdens] at hω
  linarith

end RLT.KF004
