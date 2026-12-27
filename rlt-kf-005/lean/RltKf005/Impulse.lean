/-
RLT-KF-005, part 4: impulse responses. Convolution with a finite signed measure is a filter whose transfer function is the transform of
the measure (KI-M1); that transform is continuous and determines the measure, so `H = 1` almost everywhere means `h = δ` (KI-M2).
Proposition 7.5(2) for this class (KI-P), the class contains δ and the pathwise convolutions (KI-M3), and existence (KI-E).
-/
import RltKf005.Noise

namespace RLT.KF005

open MeasureTheory ProbabilityTheory Set Filter Topology RLT.KF004

section Measures

theorem integrable_trig (ν : Measure ℝ) [hν : IsFiniteMeasure ν] (ω : ℝ) :
    Integrable (fun u => Real.cos (u * ω)) ν ∧ Integrable (fun u => Real.sin (u * ω)) ν :=
  ⟨Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun u => Real.abs_cos_le_one _),
    Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun u => Real.abs_sin_le_one _)⟩

theorem continuous_trig (ν : Measure ℝ) [hν : IsFiniteMeasure ν] :
    (Continuous fun ω => ∫ u, Real.cos (u * ω) ∂ν) ∧ Continuous fun ω => ∫ u, Real.sin (u * ω) ∂ν :=
  ⟨continuous_of_dominated (bound := fun _ => 1) (fun ω => by fun_prop) (fun ω => Eventually.of_forall fun u => Real.abs_cos_le_one _)
      (integrable_const _) (Eventually.of_forall fun u => by fun_prop),
    continuous_of_dominated (bound := fun _ => 1) (fun ω => by fun_prop) (fun ω => Eventually.of_forall fun u => Real.abs_sin_le_one _)
      (integrable_const _) (Eventually.of_forall fun u => by fun_prop)⟩

theorem continuous_transferOf (h : SignedMeasure ℝ) : Continuous (transferOf h) := by
  have a := continuous_trig h.toJordanDecomposition.posPart
  have b := continuous_trig h.toJordanDecomposition.negPart
  have e : transferOf h = fun ω => ((sint h fun u => Real.cos (u * ω) : ℝ) : ℂ) + ((-sint h fun u => Real.sin (u * ω) : ℝ) : ℂ) * Complex.I := by
    funext ω; exact (Complex.mk_eq_add_mul_I _ _)
  rw [e]
  exact (Complex.continuous_ofReal.comp (a.1.sub b.1)).add ((Complex.continuous_ofReal.comp (a.2.sub b.2).neg).mul continuous_const)

theorem transfer_transferOf (h : SignedMeasure ℝ) : Transfer (transferOf h) := by
  refine ⟨(continuous_transferOf h).measurable, fun ω => Complex.ext ?_ ?_⟩
  · simp [transferOf, sint]
  · simp only [transferOf, sint, mul_neg, Real.sin_neg, integral_neg, Complex.conj_im]
    ring

theorem charFun_trig (ν : Measure ℝ) [hν : IsFiniteMeasure ν] (t : ℝ) :
    charFun ν t = ((∫ u, Real.cos (u * t) ∂ν : ℝ) : ℂ) + ((∫ u, Real.sin (u * t) ∂ν : ℝ) : ℂ) * Complex.I := by
  obtain ⟨i1, i2⟩ := integrable_trig ν t
  have e : ∀ u : ℝ, Complex.exp (t * u * Complex.I) = ((Real.cos (u * t) : ℝ) : ℂ) + ((Real.sin (u * t) : ℝ) : ℂ) * Complex.I := fun u => by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    congr 2
    push_cast
    ring
  have h2 : ∫ u : ℝ, (((Real.cos (u * t) : ℝ) : ℂ) + ((Real.sin (u * t) : ℝ) : ℂ) * Complex.I) ∂ν
      = (∫ u : ℝ, ((Real.cos (u * t) : ℝ) : ℂ) ∂ν) + ∫ u : ℝ, ((Real.sin (u * t) : ℝ) : ℂ) * Complex.I ∂ν :=
    integral_add (i1.ofReal (𝕜 := ℂ)) ((i2.ofReal (𝕜 := ℂ)).mul_const _)
  rw [charFun_apply_real, integral_congr_ae (Eventually.of_forall e), h2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]

/-- The Jordan decomposition of the unit impulse. -/
theorem impulse_jordan : impulse.toJordanDecomposition.posPart = Measure.dirac 0 ∧ impulse.toJordanDecomposition.negPart = 0 := by
  have : impulse.toJordanDecomposition = ⟨Measure.dirac 0, 0, Measure.MutuallySingular.zero_right⟩ := by
    refine SignedMeasure.toJordanDecomposition_eq ?_
    simp [JordanDecomposition.toSignedMeasure, impulse]
  rw [this]
  exact ⟨rfl, rfl⟩

theorem sint_impulse (f : ℝ → ℝ) : sint impulse f = f 0 := by
  rw [sint, impulse_jordan.1, impulse_jordan.2]
  simp

/-- KI-M2. For a finite signed measure `h`: the transfer function is 1 almost everywhere iff `h = δ`. -/
theorem transfer_one_iff_impulse (h : SignedMeasure ℝ) : (∀ᵐ ω, transferOf h ω = 1) ↔ h = impulse := by
  constructor
  · intro hH
    have hall : transferOf h = fun _ => 1 := (Continuous.ae_eq_iff_eq volume (continuous_transferOf h) continuous_const).1 hH
    set p := h.toJordanDecomposition.posPart
    set q := h.toJordanDecomposition.negPart
    have hm : p = q + Measure.dirac 0 := by
      refine Measure.ext_of_charFun (funext fun t => ?_)
      have e := congrFun hall t
      have e1 : (∫ u, Real.cos (u * t) ∂p) - ∫ u, Real.cos (u * t) ∂q = 1 := congrArg Complex.re e
      have e2 : -((∫ u, Real.sin (u * t) ∂p) - ∫ u, Real.sin (u * t) ∂q) = 0 := congrArg Complex.im e
      obtain ⟨i1, i2⟩ := integrable_trig q t
      obtain ⟨j1, j2⟩ := integrable_trig (Measure.dirac (0 : ℝ)) t
      rw [charFun_trig, charFun_trig, integral_add_measure i1 j1, integral_add_measure i2 j2]
      congr 2
      · simp only [integral_dirac, zero_mul, Real.cos_zero]; linarith
      · simp only [integral_dirac, zero_mul, Real.sin_zero]; congr 1; linarith
    have hj := SignedMeasure.toSignedMeasure_toJordanDecomposition h
    rw [← hj, JordanDecomposition.toSignedMeasure, impulse]
    have : p.toSignedMeasure = q.toSignedMeasure + (Measure.dirac (0 : ℝ)).toSignedMeasure := by
      rw [← Measure.toSignedMeasure_add]
      exact Measure.toSignedMeasure_congr hm
    change p.toSignedMeasure - q.toSignedMeasure = _
    rw [this, add_sub_cancel_left]
  · rintro rfl
    refine Eventually.of_forall fun ω => Complex.ext ?_ ?_
    · simp [transferOf, sint_impulse]
    · simp [transferOf, sint_impulse]

theorem spanCas_shift (I : Span) (u ω : ℝ) :
    spanCas (shift I u) ω = Real.cos (u * ω) * (spanCos I ω + spanSin I ω) + Real.sin (u * ω) * (spanSin I ω - spanCos I ω) := by
  obtain ⟨e1, e2⟩ := spanFT_add I (-u) ω
  have : shift I u = ⟨I.left + -u, I.right + -u⟩ := rfl
  rw [spanCas_eq, this, e1, e2, neg_mul, Real.cos_neg, Real.sin_neg]
  ring

theorem sint_spanCas (h : SignedMeasure ℝ) (I : Span) (ω : ℝ) : sint h (fun u => spanCas (shift I u) ω) = filtSym (transferOf h) I ω := by
  have e : ∀ ν : Measure ℝ, IsFiniteMeasure ν → ∫ u, spanCas (shift I u) ω ∂ν
      = (∫ u, Real.cos (u * ω) ∂ν) * (spanCos I ω + spanSin I ω) + (∫ u, Real.sin (u * ω) ∂ν) * (spanSin I ω - spanCos I ω) := fun ν hν => by
    obtain ⟨i1, i2⟩ := integrable_trig ν ω
    simp only [spanCas_shift]
    rw [integral_add (i1.mul_const _) (i2.mul_const _), integral_mul_const, integral_mul_const]
  rw [sint, e _ inferInstance, e _ inferInstance]
  simp only [filtSym, transferOf, spanFT, sint, Complex.mul_re, Complex.mul_im]
  ring

end Measures

section Conv
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {Y Z : Span → Ω → ℝ} {S : ℝ → ℝ} {h : SignedMeasure ℝ}

theorem abs_spanCas_shift (I : Span) (u ω : ℝ) : |spanCas (shift I u) ω| ≤ 2 * (|spanCos I ω| + |spanSin I ω|) := by
  rw [spanCas_shift]
  have c := Real.abs_cos_le_one (u * ω)
  have s := Real.abs_sin_le_one (u * ω)
  have h1 : |Real.cos (u * ω) * (spanCos I ω + spanSin I ω)| ≤ |spanCos I ω| + |spanSin I ω| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) c).trans (abs_add_le _ _)
  have h2 : |Real.sin (u * ω) * (spanSin I ω - spanCos I ω)| ≤ |spanCos I ω| + |spanSin I ω| := by
    rw [abs_mul, add_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) s).trans (abs_sub _ _)
  linarith [abs_add_le (Real.cos (u * ω) * (spanCos I ω + spanSin I ω)) (Real.sin (u * ω) * (spanSin I ω - spanCos I ω))]

theorem fubini_shift (hS : Admissible S) (I : Span) {a : ℝ → ℝ} (ha : MemLp a 2 (spec S)) (ν : Measure ℝ) [hν : IsFiniteMeasure ν] :
    ∫ u, ∫ ω, a ω * spanCas (shift I u) ω ∂spec S ∂ν = ∫ ω, a ω * ∫ u, spanCas (shift I u) ω ∂ν ∂spec S ∧
      Integrable (fun ω => a ω * ∫ u, spanCas (shift I u) ω ∂ν) (spec S) := by
  have : SFinite (spec S) := by unfold spec; infer_instance
  have hb : Integrable (fun ω => ‖a ω‖ * (2 * (|spanCos I ω| + |spanSin I ω|))) (spec S) := by
    have := ha.norm.integrable_mul (((memLp_spanCos hS I).norm.add (memLp_spanSin hS I).norm).const_mul 2)
    exact this
  have hc : Continuous fun z : ℝ × ℝ => spanCas (shift I z.1) z.2 := by
    simp only [spanCas_shift]
    have c1 := (continuous_spanCos I).comp (continuous_snd (X := ℝ))
    have c2 := (continuous_spanSin I).comp (continuous_snd (X := ℝ))
    exact ((by fun_prop : Continuous fun z : ℝ × ℝ => Real.cos (z.1 * z.2)).mul (c1.add c2)).add
      ((by fun_prop : Continuous fun z : ℝ × ℝ => Real.sin (z.1 * z.2)).mul (c2.sub c1))
  have hi : Integrable (Function.uncurry fun u ω => a ω * spanCas (shift I u) ω) (ν.prod (spec S)) := by
    refine (hb.comp_snd ν).mono' ((ha.aestronglyMeasurable.comp_snd).mul hc.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (abs_spanCas_shift I z.1 z.2) (norm_nonneg _)
  constructor
  · rw [integral_integral_swap hi]
    exact integral_congr_ae (Eventually.of_forall fun ω => integral_const_mul _ _)
  · refine hi.integral_prod_right.congr (Eventually.of_forall fun ω => ?_)
    change ∫ u, a ω * spanCas (shift I u) ω ∂ν = _
    exact integral_const_mul _ _

/-- KI-M1. Convolution with a finite signed measure `h` is the filter with transfer function `∫ e^{-iuω} dh(u)`. -/
theorem IsConv.isFilter (hS : Admissible S) (hc : IsConv P Y h Z) : IsFilter P Y S (transferOf h) Z := by
  have hT := transfer_transferOf h
  refine ⟨hT, fun I => ⟨(hc I).1, ?_, fun A a hA ha h0 => ?_⟩⟩
  · -- the symbol is dominated by the total mass times the transforms of the interval
    set p := h.toJordanDecomposition.posPart
    set q := h.toJordanDecomposition.negPart
    have hb := ((memLp_spanCos hS I).norm.add (memLp_spanSin hS I).norm).const_mul (2 * (p.real univ + q.real univ))
    have hm : Measurable (filtSym (transferOf h) I) := by
      have : Continuous (spanFT I) := by
        have e : spanFT I = fun ω => ((spanCos I ω : ℝ) : ℂ) + ((spanSin I ω : ℝ) : ℂ) * Complex.I := funext fun ω => Complex.mk_eq_add_mul_I _ _
        rw [e]
        exact (Complex.continuous_ofReal.comp (continuous_spanCos I)).add ((Complex.continuous_ofReal.comp (continuous_spanSin I)).mul continuous_const)
      have hc' := (continuous_transferOf h).mul this
      exact ((Complex.continuous_re.comp hc').add (Complex.continuous_im.comp hc')).measurable
    refine hb.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [← sint_spanCas, sint]
    have k : ∀ ν : Measure ℝ, IsFiniteMeasure ν → ‖∫ u, spanCas (shift I u) ω ∂ν‖ ≤ 2 * (|spanCos I ω| + |spanSin I ω|) * ν.real univ := fun ν hν =>
      norm_integral_le_of_norm_le_const (Eventually.of_forall fun u => abs_spanCas_shift I u ω)
    refine (norm_sub_le _ _).trans ((add_le_add (k p inferInstance) (k q inferInstance)).trans (le_of_eq ?_))
    simp only [Pi.add_apply, Real.norm_eq_abs]
    ring
  · rw [(hc I).2 A hA]
    simp only [h0]
    obtain ⟨e1, i1⟩ := fubini_shift hS I ha h.toJordanDecomposition.posPart
    obtain ⟨e2, i2⟩ := fubini_shift hS I ha h.toJordanDecomposition.negPart
    rw [sint, e1, e2, ← integral_sub i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← mul_sub, ← sint_spanCas, sint]

/-- KI-M3, first half. Convolution with the unit impulse is the identity. -/
theorem isConv_impulse (hY : ∀ I, MemLp (Y I) 2 P) : IsConv P Y impulse Y :=
  fun I => ⟨hY I, fun A _ => by rw [sint_impulse]; simp [shift]⟩

/-- KI-M3, second half. A convolution integral taken path by path is a convolution of the class, when the observation is jointly
measurable along shifts and bounded in mean square. -/
theorem isConv_of_paths [hP : IsProbabilityMeasure P] (hm : ∀ I, Measurable (Function.uncurry fun u => Y (shift I u))) {C : Span → ℝ}
    (hC : ∀ I u, MemLp (Y (shift I u)) 2 P ∧ ∫ ω, Y (shift I u) ω ^ 2 ∂P ≤ C I) (h : SignedMeasure ℝ) :
    IsConv P Y h fun I ω => sint h fun u => Y (shift I u) ω := by
  intro I
  obtain ⟨m1, f1⟩ := fubini_mul (hm I) (hC I) h.toJordanDecomposition.posPart (k := fun _ => 1) measurable_const (B := 1) (by simp)
  obtain ⟨m2, f2⟩ := fubini_mul (hm I) (hC I) h.toJordanDecomposition.negPart (k := fun _ => 1) measurable_const (B := 1) (by simp)
  simp only [one_mul] at m1 m2 f1 f2
  refine ⟨m1.sub m2, fun A hA => ?_⟩
  have e := integral_sub (hA.integrable_mul m1) (hA.integrable_mul m2)
  simp only [Pi.mul_apply] at e
  simp only [sint, mul_sub]
  rw [e, f1 A hA, f2 A hA]

end Conv

section Main
variable {Ω Ω₁ Ω₂ : Type*} [mΩ : MeasurableSpace Ω] [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂] {P : Measure Ω} {μ₁ : Measure Ω₁}
  {μ₂ : Measure Ω₂} {s₁ : ℝ → Ω₁ → ℝ} {s₂ : ℝ → Ω₂ → ℝ} {N₁ : Span → Ω₁ → ℝ} {N₂ : Span → Ω₂ → ℝ} {Ss S₁ S₂ : ℝ → ℝ} {x : ℝ → Ω → ℝ}
  {Y₂ Z n : Span → Ω → ℝ}

/-- KI-P. **Proposition 7.5(2).** Let `S_s > 0` almost everywhere and `Y' = h ∗ Y₂ + n`, with `h` a finite signed measure and `n`
independent of `(s, Y₂)` with spectral density `D`. If `(s, Y')` has the law of `(s, Y_θ₁)`, then `h = δ`, `D = S_θ₁ - S_θ₂` and
`S_θ₁ - S_θ₂ ≥ 0` almost everywhere. Causality of `h` is not needed. -/
theorem proposition_7_5_2 (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂) (hpos : ∀ᵐ ω, 0 < Ss ω)
    (R : Realises P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂))) {h : SignedMeasure ℝ} (hc : IsConv P Y₂ h Z)
    {D : ℝ → ℝ} (hn : IsNoise P n D) : h = impulse ∧ (∀ᵐ ω, D ω = S₁ ω - S₂ ω) ∧ ∀ᵐ ω, 0 ≤ S₁ ω - S₂ ω := by
  have hH := hc.isFilter (moments₂ h₂ R).adm
  have G := hH.lin h₂ R
  exact ⟨(transfer_one_iff_impulse h).1 (transfer_eq_one h₁ h₂ hpos R hH), noise_density h₁ h₂ hpos G hn, difference_nonneg h₁ h₂ hpos G hn⟩

end Main

section Type0
variable {Ω₁ Ω₂ : Type} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {s₁ : ℝ → Ω₁ → ℝ}
  {s₂ : ℝ → Ω₂ → ℝ} {N₁ : Span → Ω₁ → ℝ} {N₂ : Span → Ω₂ → ℝ} {Ss S₁ S₂ : ℝ → ℝ}

/-- KI-E. For `S_s > 0` almost everywhere, a convolution plus independent noise turns `θ₂` into `θ₁` iff `S₂ ≤ S₁` almost everywhere. -/
theorem convolution_garbling_iff (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂) (hpos : ∀ᵐ ω, 0 < Ss ω) :
    (∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (x : ℝ → Ω → ℝ) (Y₂ Z n : Span → Ω → ℝ) (h : SignedMeasure ℝ),
      Realises P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂)) ∧ IsConv P Y₂ h Z) ↔ ∀ᵐ ω, S₂ ω ≤ S₁ ω := by
  constructor
  · rintro ⟨Ω, mΩ, P, x, Y₂, Z, n, h, R, hc⟩
    exact (noise_law h₁ h₂ hpos ((hc.isFilter (moments₂ h₂ R).adm).lin h₂ R)).1
  · intro hd
    obtain ⟨Ω, mΩ, P, x, Y₂, ξ, hP, hx, hY, hξ, hi, l2, l1⟩ := additive_of_dominates h₁ h₂ hd
    exact ⟨Ω, mΩ, P, x, Y₂, Y₂, ξ, impulse, ⟨hP, hx, hY, hY, hξ.meas, hi, l2, l1⟩, isConv_impulse (moments_of_law hx hY h₂ l2).memY⟩

end Type0

end RLT.KF005
