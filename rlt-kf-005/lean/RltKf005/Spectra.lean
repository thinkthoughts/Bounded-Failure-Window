/-
RLT-KF-005, part 1: the frequency side. Interval transforms vanish together almost nowhere, a symbol is determined where the signal
has power, a transfer function that acts as the identity on all intervals is 1, and covariances over intervals determine a density.
-/
import RltKf005.Defs

namespace RLT.KF005

open MeasureTheory ProbabilityTheory Set Filter Topology RLT.KF004

/-- Short intervals starting at 0. -/
noncomputable def short (n : ℕ) : Span := ⟨0, 1 / ((n : ℝ) + 1)⟩

theorem exists_short_pos (ω : ℝ) : ∃ n : ℕ, 0 < spanCos (short n) ω := by
  obtain ⟨n, hn⟩ := exists_nat_ge |ω|
  refine ⟨n, ?_⟩
  have h1 : (0 : ℝ) < n + 1 := by positivity
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ((by fun_prop : Continuous fun u : ℝ => Real.cos (u * ω)).intervalIntegrable _ _)
    (fun u hu => ?_) (by simp only [short]; positivity)
  have h2 : |u * ω| ≤ 1 := by
    rw [abs_mul, abs_of_pos hu.1]
    have h3 : u * ((n : ℝ) + 1) < 1 := by have := hu.2; simp only [short] at this; rwa [lt_div_iff₀ h1] at this
    nlinarith [abs_nonneg ω, hu.1]
  have h4 := abs_le.1 h2
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

theorem ae_neg {p : ℝ → Prop} (h : ∀ᵐ ω, p ω) : ∀ᵐ ω, p (-ω) :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h

theorem integrable_of_memLp_spec {S : ℝ → ℝ} (hs : SignalDensity S) {p : ℝ → ℝ} (hp : MemLp p 2 (spec S)) :
    Integrable fun ω => S ω / (2 * Real.pi) * p ω := by
  have := isFiniteMeasure_spec hs
  exact (integrable_spec hs.meas hs.nonneg).1 (hp.integrable one_le_two)

/-- Two functions with the same trigonometric moments against `S_s` agree wherever `S_s > 0`. -/
theorem eq_on_signal {Ss : ℝ → ℝ} (hs : SignalDensity Ss) {p q : ℝ → ℝ} (hp : MemLp p 2 (spec Ss)) (hq : MemLp q 2 (spec Ss))
    (h : ∀ t, ∫ ω, cas t ω * p ω ∂spec Ss = ∫ ω, cas t ω * q ω ∂spec Ss) : ∀ᵐ ω, 0 < Ss ω → p ω = q ω := by
  have ip := integrable_of_memLp_spec hs hp
  have iq := integrable_of_memLp_spec hs hq
  have hz := ae_zero_of_cas (ip.sub iq) fun a => by
    have e := h a
    rw [integral_spec hs.meas hs.nonneg, integral_spec hs.meas hs.nonneg] at e
    have b : ∀ {f : ℝ → ℝ}, Integrable f → Integrable fun ω => f ω * cas a ω := fun hf =>
      hf.mul_bdd (c := 2) (by unfold cas; fun_prop) (Eventually.of_forall fun ω => cas_abs_le a ω)
    have e2 := integral_sub (b ip) (b iq)
    simp only [Pi.sub_apply, sub_mul]
    rw [e2, sub_eq_zero]
    calc _ = ∫ ω, Ss ω / (2 * Real.pi) * (cas a ω * p ω) := integral_congr_ae (Eventually.of_forall fun ω => by ring)
      _ = _ := e
      _ = _ := integral_congr_ae (Eventually.of_forall fun ω => by ring)
  filter_upwards [hz] with ω hω hpos
  have h1 : Ss ω / (2 * Real.pi) * p ω - Ss ω / (2 * Real.pi) * q ω = 0 := hω
  rw [← mul_sub] at h1
  have h2 : Ss ω / (2 * Real.pi) ≠ 0 := by positivity
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h2)

theorem spanFT_neg (I : Span) (ω : ℝ) : spanFT I (-ω) = (starRingEnd ℂ) (spanFT I ω) :=
  Complex.ext (spanCos_neg I ω) (spanSin_neg I ω)

theorem filtSym_neg {H : ℝ → ℂ} (hH : Transfer H) (I : Span) (ω : ℝ) :
    filtSym H I (-ω) = (H ω * spanFT I ω).re - (H ω * spanFT I ω).im := by
  have : H (-ω) * spanFT I (-ω) = (starRingEnd ℂ) (H ω * spanFT I ω) := by rw [map_mul, hH.herm, spanFT_neg]
  rw [filtSym, this, Complex.conj_re, Complex.conj_im, ← sub_eq_add_neg]

theorem filtSym_one (I : Span) : filtSym (fun _ => 1) I = spanCas I := by
  funext ω
  rw [filtSym, one_mul, spanCas_eq]
  rfl

/-- If the filtered symbol of every interval is that of the interval wherever `S_s > 0`, then `H = 1` there. -/
theorem transfer_one_of_symbols {Ss : ℝ → ℝ} (he : ∀ ω, Ss (-ω) = Ss ω) {H : ℝ → ℂ} (hH : Transfer H)
    (h : ∀ I, ∀ᵐ ω, 0 < Ss ω → filtSym H I ω = spanCas I ω) : ∀ᵐ ω, 0 < Ss ω → H ω = 1 := by
  have h1 : ∀ᵐ ω, ∀ n : ℕ, 0 < Ss ω → filtSym H (short n) ω = spanCas (short n) ω := ae_all_iff.2 fun n => h (short n)
  filter_upwards [h1, ae_neg h1] with ω a b hpos
  obtain ⟨n, hn⟩ := exists_short_pos ω
  have a' := a n hpos
  have b' := b n (by rwa [he])
  rw [filtSym_neg hH, spanCas_eq, spanCos_neg, spanSin_neg] at b'
  rw [filtSym, spanCas_eq] at a'
  have e1 : (H ω * spanFT (short n) ω).re = spanCos (short n) ω := by linarith
  have e2 : (H ω * spanFT (short n) ω).im = spanSin (short n) ω := by linarith
  have e3 : H ω * spanFT (short n) ω = 1 * spanFT (short n) ω := by
    rw [one_mul]; exact Complex.ext e1 e2
  refine mul_right_cancel₀ (fun h0 => ?_) e3
  have := congrArg Complex.re h0
  simp only [spanFT, Complex.zero_re] at this
  exact hn.ne' this

theorem spanFT_add (I : Span) (t ω : ℝ) : spanCos ⟨I.left + t, I.right + t⟩ ω = Real.cos (t * ω) * spanCos I ω - Real.sin (t * ω) * spanSin I ω ∧
    spanSin ⟨I.left + t, I.right + t⟩ ω = Real.sin (t * ω) * spanCos I ω + Real.cos (t * ω) * spanSin I ω := by
  have i1 : IntervalIntegrable (fun u => Real.cos (u * ω)) volume I.left I.right := (by fun_prop : Continuous fun u : ℝ => Real.cos (u * ω)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun u => Real.sin (u * ω)) volume I.left I.right := (by fun_prop : Continuous fun u : ℝ => Real.sin (u * ω)).intervalIntegrable _ _
  constructor
  · rw [spanCos, spanCos, spanSin, ← intervalIntegral.integral_comp_add_right (fun u => Real.cos (u * ω)), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (i1.const_mul _) (i2.const_mul _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [add_mul, Real.cos_add]
    ring
  · rw [spanSin, spanCos, spanSin, ← intervalIntegral.integral_comp_add_right (fun u => Real.sin (u * ω)), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [add_mul, Real.sin_add]
    ring

/-- An even weight whose covariances over all pairs of intervals vanish is zero almost everywhere. -/
theorem weight_zero {c : ℝ → ℝ} (he : ∀ ω, c (-ω) = c ω)
    (hi : ∀ I : Span, Integrable fun ω => c ω * (spanCos I ω ^ 2 + spanSin I ω ^ 2))
    (h : ∀ I J : Span, ∫ ω, c ω * (spanCos I ω * spanCos J ω + spanSin I ω * spanSin J ω) = 0) : c =ᵐ[volume] 0 := by
  have key : ∀ n : ℕ, (fun ω => c ω * (spanCos (short n) ω ^ 2 + spanSin (short n) ω ^ 2)) =ᵐ[volume] 0 := fun n => by
    set g : ℝ → ℝ := fun ω => c ω * (spanCos (short n) ω ^ 2 + spanSin (short n) ω ^ 2)
    have hg : ∀ ω, g (-ω) = g ω := fun ω => by simp only [g, he, spanCos_neg, spanSin_neg, neg_sq]
    refine ae_zero_of_cas (hi _) fun t => ?_
    have ic : Integrable fun ω => g ω * Real.cos (t * ω) :=
      (hi _).mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun ω => by simpa using Real.abs_cos_le_one _)
    have is : Integrable fun ω => g ω * Real.sin (t * ω) :=
      (hi _).mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun ω => by simpa using Real.abs_sin_le_one _)
    have e1 : ∫ ω, g ω * Real.cos (t * ω) = 0 := by
      rw [← h (short n) ⟨(short n).left + t, (short n).right + t⟩]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [(spanFT_add (short n) t ω).1, (spanFT_add (short n) t ω).2, g]
      ring
    have e2 : ∫ ω, g ω * Real.sin (t * ω) = 0 := by
      have := integral_neg_eq_self (fun ω => g ω * Real.sin (t * ω)) volume
      simp only [hg, mul_neg, Real.sin_neg, integral_neg] at this
      linarith
    have e3 := integral_add ic is
    simp only [cas, mul_add]
    rw [e3, e1, e2, add_zero]
  filter_upwards [ae_all_iff.2 key] with ω hω
  obtain ⟨n, hn⟩ := exists_short_pos ω
  exact (mul_eq_zero.1 (hω n)).resolve_right (by positivity)

theorem integrable_span_sq {S : ℝ → ℝ} (hS : Admissible S) (I : Span) :
    Integrable fun ω => S ω * (spanCos I ω ^ 2 + spanSin I ω ^ 2) := by
  have h1 := (memLp_spec hS.meas hS.nonneg (continuous_spanCos I).aestronglyMeasurable).1 (memLp_spanCos hS I)
  have h2 := (memLp_spec hS.meas hS.nonneg (continuous_spanSin I).aestronglyMeasurable).1 (memLp_spanSin hS I)
  refine ((h1.add h2).const_mul (2 * Real.pi)).congr (Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply]
  field_simp

/-- KI-U. A noise family has only one spectral density, up to null sets. -/
theorem density_unique {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {N : Span → Ω → ℝ} {D D' : ℝ → ℝ} (h : IsNoise P N D)
    (h' : IsNoise P N D') : D =ᵐ[volume] D' := by
  have a := h.dens
  have a' := h'.dens
  have hz : (fun ω => D ω - D' ω) =ᵐ[volume] 0 := by
    refine weight_zero (fun ω => by rw [a.even, a'.even]) (fun I => ?_) fun I J => ?_
    · exact ((integrable_span_sq a I).sub (integrable_span_sq a' I)).congr (Eventually.of_forall fun ω => (sub_mul _ _ _).symm)
    · have i : ∀ {S : ℝ → ℝ}, Admissible S → Integrable fun ω => S ω * (spanCos I ω * spanCos J ω + spanSin I ω * spanSin J ω) := fun hS => by
        have := (integrable_spec hS.meas hS.nonneg).1 (((memLp_spanCos hS I).integrable_mul (memLp_spanCos hS J)).add
          ((memLp_spanSin hS I).integrable_mul (memLp_spanSin hS J)))
        refine (this.const_mul (2 * Real.pi)).congr (Eventually.of_forall fun ω => ?_)
        simp only [Pi.add_apply, Pi.mul_apply]
        field_simp
      have e : ∀ {S : ℝ → ℝ}, Admissible S → ∫ ω, S ω * (spanCos I ω * spanCos J ω + spanSin I ω * spanSin J ω)
          = 2 * Real.pi * ∫ ω, (spanCos I ω * spanCos J ω + spanSin I ω * spanSin J ω) ∂spec S := fun hS => by
        rw [integral_spec hS.meas hS.nonneg, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        field_simp
      simp only [sub_mul]
      rw [integral_sub (i a) (i a'), e a, e a', ← h.cov, ← h'.cov, sub_self]
  filter_upwards [hz] with ω hω using sub_eq_zero.1 hω

end RLT.KF005
