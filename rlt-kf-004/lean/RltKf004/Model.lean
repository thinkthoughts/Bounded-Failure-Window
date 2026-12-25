/-
RLT-KF-004, part 3: the model of REGISTRATION.md, section 3, and the calculus of symbols (KE-S1, KE-S2, KE-A2). A linear functional
of the signal has a symbol: its real (Hartley) transform. Mean products of functionals are integrals of products of symbols.
-/
import RltKf004.Spectral

namespace RLT.KF004

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

section Transforms

theorem continuous_spanCos (I : Span) : Continuous (spanCos I) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _

theorem continuous_spanSin (I : Span) : Continuous (spanSin I) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _

theorem spanCos_neg (I : Span) (ω : ℝ) : spanCos I (-ω) = spanCos I ω := by simp [spanCos]

theorem spanSin_neg (I : Span) (ω : ℝ) : spanSin I (-ω) = -spanSin I ω := by simp [spanSin]

theorem mul_spanCos (I : Span) (ω : ℝ) : ω * spanCos I ω = Real.sin (I.right * ω) - Real.sin (I.left * ω) := by
  rw [spanCos, intervalIntegral.mul_integral_comp_mul_right, integral_cos]

theorem mul_spanSin (I : Span) (ω : ℝ) : ω * spanSin I ω = Real.cos (I.left * ω) - Real.cos (I.right * ω) := by
  rw [spanSin, intervalIntegral.mul_integral_comp_mul_right, integral_sin]

theorem sq_bound {x ω L : ℝ} (h1 : |x| ≤ L) (h2 : |ω * x| ≤ 2) : x ^ 2 ≤ (L ^ 2 + 4) / (1 + ω ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  have h3 : x ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])
  have h4 : (ω * x) ^ 2 ≤ 2 ^ 2 := sq_le_sq' (by linarith [neg_abs_le (ω * x)]) (by linarith [le_abs_self (ω * x)])
  nlinarith

theorem spanCos_sq_le (I : Span) (ω : ℝ) : spanCos I ω ^ 2 ≤ (|I.right - I.left| ^ 2 + 4) / (1 + ω ^ 2) := by
  refine sq_bound ?_ ?_
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := I.left) (b := I.right) (C := 1) (f := fun u => Real.cos (u * ω))
      fun u _ => Real.abs_cos_le_one _
    simpa [spanCos] using this
  · rw [mul_spanCos]
    refine (abs_sub _ _).trans ?_
    linarith [Real.abs_sin_le_one (I.right * ω), Real.abs_sin_le_one (I.left * ω)]

theorem spanSin_sq_le (I : Span) (ω : ℝ) : spanSin I ω ^ 2 ≤ (|I.right - I.left| ^ 2 + 4) / (1 + ω ^ 2) := by
  refine sq_bound ?_ ?_
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := I.left) (b := I.right) (C := 1) (f := fun u => Real.sin (u * ω))
      fun u _ => Real.abs_sin_le_one _
    simpa [spanSin] using this
  · rw [mul_spanSin]
    refine (abs_sub _ _).trans ?_
    linarith [Real.abs_cos_le_one (I.right * ω), Real.abs_cos_le_one (I.left * ω)]

theorem memLp_of_sq_le {S : ℝ → ℝ} (hS : Admissible S) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (h : ∀ ω, f ω ^ 2 ≤ C / (1 + ω ^ 2)) :
    MemLp f 2 (spec S) := by
  rw [memLp_spec hS.meas hS.nonneg hf.aestronglyMeasurable]
  refine (hS.integrable.const_mul (C / (2 * Real.pi))).mono' ?_ (Eventually.of_forall fun ω => ?_)
  · exact ((hS.meas.div_const _).mul (hf.measurable.pow_const 2)).aestronglyMeasurable
  · have h1 : 0 ≤ S ω / (2 * Real.pi) := div_nonneg (hS.nonneg ω) (by positivity)
    rw [Real.norm_of_nonneg (mul_nonneg h1 (sq_nonneg _))]
    calc S ω / (2 * Real.pi) * f ω ^ 2 ≤ S ω / (2 * Real.pi) * (C / (1 + ω ^ 2)) := mul_le_mul_of_nonneg_left (h ω) h1
      _ = _ := by ring

theorem spanCas_eq (I : Span) (ω : ℝ) : spanCas I ω = spanCos I ω + spanSin I ω := by
  unfold spanCas cas spanCos spanSin
  exact intervalIntegral.integral_add ((by fun_prop : Continuous fun u => Real.cos (u * ω)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun u => Real.sin (u * ω)).intervalIntegrable _ _)

theorem memLp_spanCos {S : ℝ → ℝ} (hS : Admissible S) (I : Span) : MemLp (spanCos I) 2 (spec S) :=
  memLp_of_sq_le hS (continuous_spanCos I) (spanCos_sq_le I)

theorem memLp_spanSin {S : ℝ → ℝ} (hS : Admissible S) (I : Span) : MemLp (spanSin I) 2 (spec S) :=
  memLp_of_sq_le hS (continuous_spanSin I) (spanSin_sq_le I)

theorem memLp_spanCas {S : ℝ → ℝ} (hS : Admissible S) (I : Span) : MemLp (spanCas I) 2 (spec S) := by
  have : spanCas I = spanCos I + spanSin I := funext (spanCas_eq I)
  rw [this]
  exact (memLp_spanCos hS I).add (memLp_spanSin hS I)

/-- Odd functions integrate to zero against an even density. -/
theorem integral_odd {S : ℝ → ℝ} (hm : Measurable S) (h0 : ∀ ω, 0 ≤ S ω) (he : ∀ ω, S (-ω) = S ω) {f : ℝ → ℝ} (hf : ∀ ω, f (-ω) = -f ω) :
    ∫ ω, f ω ∂spec S = 0 := by
  rw [integral_spec hm h0]
  have h := integral_neg_eq_self (fun ω => S ω / (2 * Real.pi) * f ω) volume
  simp only [he, hf, mul_neg, integral_neg] at h
  linarith

/-- Products of `C + S`, with `C` even and `S` odd, reduce to the real part of the product of Fourier transforms. -/
theorem integral_hartley {S : ℝ → ℝ} (hm : Measurable S) (h0 : ∀ ω, 0 ≤ S ω) (he : ∀ ω, S (-ω) = S ω) {C₁ C₂ S₁ S₂ : ℝ → ℝ}
    (c₁ : MemLp C₁ 2 (spec S)) (c₂ : MemLp C₂ 2 (spec S)) (s₁ : MemLp S₁ 2 (spec S)) (s₂ : MemLp S₂ 2 (spec S))
    (e₁ : ∀ ω, C₁ (-ω) = C₁ ω) (e₂ : ∀ ω, C₂ (-ω) = C₂ ω) (o₁ : ∀ ω, S₁ (-ω) = -S₁ ω) (o₂ : ∀ ω, S₂ (-ω) = -S₂ ω) :
    ∫ ω, (C₁ ω + S₁ ω) * (C₂ ω + S₂ ω) ∂spec S = ∫ ω, (C₁ ω * C₂ ω + S₁ ω * S₂ ω) ∂spec S := by
  have h1 : ∫ ω, (C₁ ω * S₂ ω + S₁ ω * C₂ ω) ∂spec S = 0 := integral_odd hm h0 he fun ω => by rw [e₁, e₂, o₁, o₂]; ring
  have i1 : Integrable (fun ω => C₁ ω * C₂ ω + S₁ ω * S₂ ω) (spec S) := (c₁.integrable_mul c₂).add (s₁.integrable_mul s₂)
  have i2 : Integrable (fun ω => C₁ ω * S₂ ω + S₁ ω * C₂ ω) (spec S) := (c₁.integrable_mul s₂).add (s₁.integrable_mul c₂)
  rw [← add_zero (∫ ω, (C₁ ω * C₂ ω + S₁ ω * S₂ ω) ∂spec S), ← h1, ← integral_add i1 i2]
  exact integral_congr_ae (Eventually.of_forall fun ω => by ring)

end Transforms

section Symbols
variable {ι κ Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ρ : Measure ℝ} {X : ι → Ω → ℝ} {x : ι → ℝ → ℝ}

theorem Sym.self (hX : ∀ i, MemLp (X i) 2 μ) (hx : ∀ i, MemLp (x i) 2 ρ) (i : ι) : Sym μ ρ X x (X i) (x i) :=
  ⟨hX i, hx i, fun _ _ _ _ h => h i⟩

theorem Sym.near (hX : ∀ i, MemLp (X i) 2 μ) {Z : Ω → ℝ} {p : ℝ → ℝ} (h : Sym μ ρ X x Z p) : Near μ X Z :=
  near_of_orth hX h.1 fun A hA h0 => by
    have := h.2.2 A 0 hA MemLp.zero (by simpa using h0)
    simpa using this

theorem Sym.sub {Z Z' : Ω → ℝ} {p p' : ℝ → ℝ} (h : Sym μ ρ X x Z p) (h' : Sym μ ρ X x Z' p') :
    Sym μ ρ X x (fun ω => Z ω - Z' ω) (fun ω => p ω - p' ω) := by
  refine ⟨h.1.sub h'.1, h.2.1.sub h'.2.1, fun A a hA ha h0 => ?_⟩
  have e1 := integral_sub (hA.integrable_mul h.1) (hA.integrable_mul h'.1)
  have e2 := integral_sub (ha.integrable_mul h.2.1) (ha.integrable_mul h'.2.1)
  simp only [Pi.mul_apply] at e1 e2
  simp only [mul_sub]
  rw [e1, e2, h.2.2 A a hA ha h0, h'.2.2 A a hA ha h0]

theorem integral_mul_comb {ν : Measure Ω} {Z : κ → Ω → ℝ} (hZ : ∀ k, MemLp (Z k) 2 ν) {A : Ω → ℝ} (hA : MemLp A 2 ν) (c : κ →₀ ℝ) :
    ∫ ω, A ω * comb Z c ω ∂ν = ∑ k ∈ c.support, c k * ∫ ω, A ω * Z k ω ∂ν := by
  have hi : ∀ k ∈ c.support, Integrable (fun ω => c k * (A ω * Z k ω)) ν := fun k _ => (hA.integrable_mul (hZ k)).const_mul _
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ hi]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [comb, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem Sym.comb {Z : κ → Ω → ℝ} {p : κ → ℝ → ℝ} (h : ∀ k, Sym μ ρ X x (Z k) (p k)) (c : κ →₀ ℝ) :
    Sym μ ρ X x (KF004.comb Z c) (KF004.comb p c) := by
  refine ⟨memLp_comb (fun k => (h k).1) c, memLp_comb (fun k => (h k).2.1) c, fun A a hA ha h0 => ?_⟩
  rw [integral_mul_comb (fun k => (h k).1) hA, integral_mul_comb (fun k => (h k).2.1) ha]
  exact Finset.sum_congr rfl fun k _ => by rw [(h k).2.2 A a hA ha h0]

/-- Mean products of functionals are integrals of products of symbols, once this holds for the generating family. -/
theorem Sym.integral_mul (hX : ∀ i, MemLp (X i) 2 μ) (hx : ∀ i, MemLp (x i) 2 ρ)
    (hg : ∀ i j, ∫ ω, X i ω * X j ω ∂μ = ∫ ω, x i ω * x j ω ∂ρ) {Z Z' : Ω → ℝ} {p p' : ℝ → ℝ} (h : Sym μ ρ X x Z p)
    (h' : Sym μ ρ X x Z' p') : ∫ ω, Z ω * Z' ω ∂μ = ∫ ω, p ω * p' ω ∂ρ := by
  refine h'.2.2 Z p h.1 h.2.1 fun i => ?_
  have := h.2.2 (X i) (x i) (hX i) (hx i) fun j => hg i j
  simpa only [mul_comm] using this

/-- Square-integrability of weighted time integrals, and exchange of the integrals. -/
theorem fubini_mul {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {μ' : Measure Ω'} [hf : IsFiniteMeasure μ'] {F : ℝ → Ω' → ℝ}
    (hF : Measurable (Function.uncurry F)) {C : ℝ} (hF2 : ∀ u, MemLp (F u) 2 μ' ∧ ∫ ω, F u ω ^ 2 ∂μ' ≤ C) (ν : Measure ℝ)
    [hν : IsFiniteMeasure ν] {k : ℝ → ℝ} (hk : Measurable k) {B : ℝ} (hB : ∀ u, |k u| ≤ B) :
    MemLp (fun ω => ∫ u, k u * F u ω ∂ν) 2 μ' ∧
      ∀ A : Ω' → ℝ, MemLp A 2 μ' → ∫ ω, A ω * ∫ u, k u * F u ω ∂ν ∂μ' = ∫ u, k u * ∫ ω, A ω * F u ω ∂μ' ∂ν := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set G : Ω' × ℝ → ℝ := fun z => k z.2 * F z.2 z.1
  have hG : Measurable G := (hk.comp measurable_snd).mul (hF.comp measurable_swap)
  have hG2 : MemLp G 2 (μ'.prod ν) := by
    rw [memLp_two_iff_integrable_sq hG.aestronglyMeasurable, integrable_prod_iff' (hG.pow_const 2).aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun u => ?_, ?_⟩
    · simp only [G, mul_pow]
      exact (hF2 u).1.integrable_sq.const_mul _
    · refine Integrable.of_bound (C := B ^ 2 * C) ?_ (Eventually.of_forall fun u => ?_)
      · exact ((hG.pow_const 2).norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
      · rw [Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
        simp only [G, mul_pow, Real.norm_of_nonneg (mul_nonneg (sq_nonneg (k u)) (sq_nonneg _))]
        rw [integral_const_mul]
        have h1 : k u ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith [neg_abs_le (k u), hB u]) (by linarith [le_abs_self (k u), hB u])
        exact mul_le_mul h1 (hF2 u).2 (integral_nonneg fun ω => sq_nonneg _) (sq_nonneg _)
  have hI := (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).1 hG2
  refine ⟨?_, fun A hA => ?_⟩
  · have hm : AEStronglyMeasurable (fun ω => ∫ u, k u * F u ω ∂ν) μ' := (hG.stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm]
    refine (hI.integral_prod_left.const_mul (ν.real univ)).mono' (hm.pow 2) ?_
    filter_upwards [hI.prod_right_ae] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hgm : AEStronglyMeasurable (fun u => G (ω, u)) ν := (hG.comp measurable_prodMk_left).aestronglyMeasurable
    have hg : MemLp (fun u => G (ω, u)) 2 ν := (memLp_two_iff_integrable_sq hgm).2 hω
    exact sq_integral_le_measure hg
  · have hA' : MemLp (fun z : Ω' × ℝ => A z.1) 2 (μ'.prod ν) := hA.comp_fst ν
    have hi : Integrable (Function.uncurry fun ω u => A ω * (k u * F u ω)) (μ'.prod ν) := hA'.integrable_mul hG2
    simp only [← integral_const_mul]
    rw [integral_integral_swap hi]
    exact integral_congr_ae (Eventually.of_forall fun u => integral_congr_ae (Eventually.of_forall fun ω => by ring))
where
  sq_integral_le_measure {ν : Measure ℝ} [IsFiniteMeasure ν] {g : ℝ → ℝ} (hg : MemLp g 2 ν) :
      (∫ u, g u ∂ν) ^ 2 ≤ ν.real univ * ∫ u, g u ^ 2 ∂ν := by
    have h1 := (inner_toLp (memLp_const (1 : ℝ)) hg)
    have h2 := abs_real_inner_le_norm ((memLp_const (1 : ℝ)).toLp _) (hg.toLp g)
    rw [h1] at h2
    have h3 := sq_le_sq' (by linarith [neg_abs_le (∫ u, 1 * g u ∂ν), h2]) ((le_abs_self _).trans h2)
    rw [mul_pow, norm_toLp_sq, norm_toLp_sq] at h3
    simpa using h3

/-- KE-S1. A weighted time integral of the generating family has the weighted integral of the symbols as its symbol. -/
theorem Sym.weighted {X : ℝ → Ω → ℝ} {x : ℝ → ℝ → ℝ} [h1 : IsFiniteMeasure μ] [h2 : IsFiniteMeasure ρ] (hX : Measurable (Function.uncurry X))
    (hx : Measurable (Function.uncurry x)) {C : ℝ} (hX2 : ∀ u, MemLp (X u) 2 μ ∧ ∫ ω, X u ω ^ 2 ∂μ ≤ C)
    (hx2 : ∀ u, MemLp (x u) 2 ρ ∧ ∫ ω, x u ω ^ 2 ∂ρ ≤ C) (ν : Measure ℝ) [hν : IsFiniteMeasure ν] {k : ℝ → ℝ} (hk : Measurable k)
    {B : ℝ} (hB : ∀ u, |k u| ≤ B) :
    Sym μ ρ X x (fun ω => ∫ u, k u * X u ω ∂ν) (fun ω => ∫ u, k u * x u ω ∂ν) := by
  obtain ⟨m1, f1⟩ := fubini_mul hX hX2 ν hk hB
  obtain ⟨m2, f2⟩ := fubini_mul hx hx2 ν hk hB
  refine ⟨m1, m2, fun A a hA ha h0 => ?_⟩
  rw [f1 A hA, f2 a ha]
  simp only [h0]

end Symbols

end RLT.KF004
