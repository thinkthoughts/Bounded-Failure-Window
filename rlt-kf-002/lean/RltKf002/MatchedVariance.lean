/-
RLT-KF-002: correlation time at matched variance (thesis section 6.2, Proposition 6.10 and Counterexample 6.11).

Every statement is exact algebra or real analysis about the printed formulas. That the printed Riccati equation
governs the steady-state error covariance, and that its positive root is optimal over all estimators, are premises
and are not stated here. `r` stands for the tolerance R². Row identifiers: REGISTRATION.md section 4.
-/
import Mathlib

namespace RLT.KF002
open Set Filter Topology

/-! ## Definitions -/

/-- A(τ) = (1 − λτ)²/τ. -/
noncomputable def coefA (lam tau : ℝ) : ℝ := (1 - lam * tau) ^ 2 / tau

/-- B = 4(Σ + λv). -/
def coefB (lam Sig v : ℝ) : ℝ := 4 * (Sig + lam * v)

/-- C = 4Σv. -/
def coefC (Sig v : ℝ) : ℝ := 4 * Sig * v

/-- The printed closed form 2C/(B + √(B² + 4AC)). -/
noncomputable def rootP (A B C : ℝ) : ℝ := 2 * C / (B + Real.sqrt (B ^ 2 + 4 * A * C))

/-- P(τ): the closed form at the registered coefficients. -/
noncomputable def errP (lam Sig v tau : ℝ) : ℝ := rootP (coefA lam tau) (coefB lam Sig v) (coefC Sig v)

/-- P_max = Σv/(Σ + λv). -/
noncomputable def peakP (lam Sig v : ℝ) : ℝ := Sig * v / (Sig + lam * v)

/-- A_R = (C − BR²)/R⁴, with r = R². -/
noncomputable def thrA (lam Sig v r : ℝ) : ℝ := (coefC Sig v - coefB lam Sig v * r) / r ^ 2

/-- τ₋. -/
noncomputable def tauMinus (lam Sig v r : ℝ) : ℝ :=
  ((2 * lam + thrA lam Sig v r) - Real.sqrt (thrA lam Sig v r * (4 * lam + thrA lam Sig v r))) / (2 * lam ^ 2)

/-- τ₊. -/
noncomputable def tauPlus (lam Sig v r : ℝ) : ℝ :=
  ((2 * lam + thrA lam Sig v r) + Real.sqrt (thrA lam Sig v r * (4 * lam + thrA lam Sig v r))) / (2 * lam ^ 2)

/-- 𝓕(R²) = {τ > 0 : P(τ) > R²}, the strict convention of section 2.1. -/
def failureSet (lam Sig v r : ℝ) : Set ℝ := {tau | 0 < tau ∧ r < errP lam Sig v tau}

/-- A window: one open interval bounded away from both ends of (0, ∞). -/
def IsWindow (S : Set ℝ) : Prop := ∃ a b : ℝ, 0 < a ∧ a < b ∧ S = Ioo a b

/-! ## KT-Q1: the algebraic step from the printed Riccati equation to the quadratic -/

theorem riccati_iff_quadratic {lam Sig v tau : ℝ} (P : ℝ) (hS : 0 < Sig) (hv : 0 < v) (ht : 0 < tau) :
    0 = -2 * lam * P + 2 * Sig - ((1 / tau - lam) * P + 2 * Sig) ^ 2 / (2 * Sig + 2 * v / tau) ↔
      coefA lam tau * P ^ 2 + coefB lam Sig v * P - coefC Sig v = 0 := by
  have hR : 0 < 2 * Sig + 2 * v / tau := by positivity
  have key : coefA lam tau * P ^ 2 + coefB lam Sig v * P - coefC Sig v =
      -tau * (2 * Sig + 2 * v / tau) *
        (-2 * lam * P + 2 * Sig - ((1 / tau - lam) * P + 2 * Sig) ^ 2 / (2 * Sig + 2 * v / tau)) := by
    have clear (R u w : ℝ) (h : R ≠ 0) : -tau * R * (u - w / R) = -tau * (R * u - w) := by field_simp
    rw [clear _ _ _ hR.ne']
    unfold coefA coefB coefC
    field_simp
    ring
  rw [key]
  have : -tau * (2 * Sig + 2 * v / tau) ≠ 0 := mul_ne_zero (neg_ne_zero.2 ht.ne') hR.ne'
  constructor
  · intro h; rw [← h, mul_zero]
  · intro h; exact ((mul_eq_zero.1 h).resolve_left this).symm

/-! ## KT-R: the positive root -/

section Root
variable {A B C : ℝ}

theorem rootP_den_pos (hB : 0 < B) : 0 < B + Real.sqrt (B ^ 2 + 4 * A * C) := by positivity

theorem rootP_pos (hB : 0 < B) (hC : 0 < C) : 0 < rootP A B C :=
  div_pos (by positivity) (rootP_den_pos hB)

theorem rootP_quadratic (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C) :
    A * rootP A B C ^ 2 + B * rootP A B C - C = 0 := by
  have hs := Real.sq_sqrt (show 0 ≤ B ^ 2 + 4 * A * C by positivity)
  have hd := (rootP_den_pos (A := A) (C := C) hB).ne'
  unfold rootP
  set s := Real.sqrt (B ^ 2 + 4 * A * C)
  field_simp
  linear_combination (-C) * hs

theorem posRoot_iff (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C) {p : ℝ} (hp : 0 < p) :
    A * p ^ 2 + B * p - C = 0 ↔ p = rootP A B C := by
  have h0 := rootP_quadratic hA hB hC
  have hr := rootP_pos (A := A) hB hC
  constructor
  · intro h
    have hf : (p - rootP A B C) * (A * (p + rootP A B C) + B) = 0 := by linear_combination h - h0
    have : A * (p + rootP A B C) + B ≠ 0 := by positivity
    exact sub_eq_zero.1 ((mul_eq_zero.1 hf).resolve_right this)
  · rintro rfl; exact h0

theorem existsUnique_posRoot (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C) :
    ∃! p : ℝ, 0 < p ∧ A * p ^ 2 + B * p - C = 0 :=
  ⟨rootP A B C, ⟨rootP_pos hB hC, rootP_quadratic hA hB hC⟩, fun _ h => (posRoot_iff hA hB hC h.1).1 h.2⟩

theorem rootP_zero (hB : 0 < B) : rootP 0 B C = C / B := by
  unfold rootP
  rw [show B ^ 2 + 4 * 0 * C = B ^ 2 by ring, Real.sqrt_sq hB.le]
  field_simp
  ring

theorem rootP_eq_textbook (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    rootP A B C = (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A) := by
  have hs := Real.sq_sqrt (show 0 ≤ B ^ 2 + 4 * A * C by positivity)
  have hd := (rootP_den_pos (A := A) (C := C) hB).ne'
  unfold rootP
  set s := Real.sqrt (B ^ 2 + 4 * A * C)
  rw [div_eq_div_iff hd (by positivity)]
  linear_combination (-1 : ℝ) * hs

theorem rootP_strictAntiOn (hB : 0 < B) (hC : 0 < C) : StrictAntiOn (fun A => rootP A B C) (Ici 0) := by
  intro a ha b hb hab
  have ha' : 0 ≤ a := ha
  have : Real.sqrt (B ^ 2 + 4 * a * C) < Real.sqrt (B ^ 2 + 4 * b * C) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  exact div_lt_div_of_pos_left (by positivity) (rootP_den_pos hB) (by linarith)

end Root

section Param
variable {lam Sig v : ℝ}

theorem coefA_nonneg {tau : ℝ} (ht : 0 < tau) : 0 ≤ coefA lam tau := by unfold coefA; positivity

theorem coefB_pos (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) : 0 < coefB lam Sig v := by unfold coefB; positivity

theorem coefC_pos (hS : 0 < Sig) (hv : 0 < v) : 0 < coefC Sig v := by unfold coefC; positivity

theorem errP_pos (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) (tau : ℝ) : 0 < errP lam Sig v tau :=
  rootP_pos (coefB_pos hl hS hv) (coefC_pos hS hv)

theorem errP_quadratic (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) {tau : ℝ} (ht : 0 < tau) :
    coefA lam tau * errP lam Sig v tau ^ 2 + coefB lam Sig v * errP lam Sig v tau - coefC Sig v = 0 :=
  rootP_quadratic (coefA_nonneg ht) (coefB_pos hl hS hv) (coefC_pos hS hv)

theorem errP_iff (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) {tau p : ℝ} (ht : 0 < tau) (hp : 0 < p) :
    coefA lam tau * p ^ 2 + coefB lam Sig v * p - coefC Sig v = 0 ↔ p = errP lam Sig v tau :=
  posRoot_iff (coefA_nonneg ht) (coefB_pos hl hS hv) (coefC_pos hS hv) hp

theorem existsUnique_errP (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) {tau : ℝ} (ht : 0 < tau) :
    ∃! p : ℝ, 0 < p ∧ coefA lam tau * p ^ 2 + coefB lam Sig v * p - coefC Sig v = 0 :=
  existsUnique_posRoot (coefA_nonneg ht) (coefB_pos hl hS hv) (coefC_pos hS hv)

theorem coefA_eq_zero_iff (hl : 0 < lam) {tau : ℝ} (ht : 0 < tau) : coefA lam tau = 0 ↔ tau = 1 / lam := by
  unfold coefA
  rw [div_eq_zero_iff, or_iff_left ht.ne', sq_eq_zero_iff, eq_div_iff hl.ne']
  constructor <;> intro h <;> linarith

/-! ## KT-U, KT-P: unimodality and the maximum -/

theorem coefA_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    coefA lam s - coefA lam t = (t - s) * (1 - lam ^ 2 * (s * t)) / (s * t) := by
  unfold coefA; field_simp; ring

theorem coefA_strictAntiOn (hl : 0 < lam) : StrictAntiOn (coefA lam) (Ioc 0 (1 / lam)) := by
  intro s hs t ht hst
  have h1 : lam * t ≤ 1 := by have := (le_div_iff₀ hl).1 ht.2; linarith
  have h2 : lam * s < 1 := lt_of_lt_of_le (mul_lt_mul_of_pos_left hst hl) h1
  have h3 : lam ^ 2 * (s * t) < 1 := by
    have := mul_lt_mul h2 h1 (mul_pos hl ht.1) zero_le_one
    nlinarith
  have := coefA_sub (lam := lam) hs.1 ht.1
  have : 0 < (t - s) * (1 - lam ^ 2 * (s * t)) / (s * t) :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hs.1 ht.1)
  linarith

theorem coefA_strictMonoOn (hl : 0 < lam) : StrictMonoOn (coefA lam) (Ici (1 / lam)) := by
  intro s hs t ht hst
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have ht0 : 0 < t := hs0.trans hst
  have h1 : 1 ≤ lam * s := by have := (div_le_iff₀ hl).1 hs; linarith
  have h2 : 1 < lam * t := lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hst hl)
  have h3 : 1 < lam ^ 2 * (s * t) := by nlinarith
  have := coefA_sub (lam := lam) hs0 ht0
  have : (t - s) * (1 - lam ^ 2 * (s * t)) / (s * t) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (mul_pos hs0 ht0)
  linarith

theorem errP_strictMonoOn (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) :
    StrictMonoOn (errP lam Sig v) (Ioc 0 (1 / lam)) := fun _ hs _ ht hst =>
  rootP_strictAntiOn (coefB_pos hl hS hv) (coefC_pos hS hv) (coefA_nonneg ht.1) (coefA_nonneg hs.1)
    (coefA_strictAntiOn hl hs ht hst)

theorem errP_strictAntiOn (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) :
    StrictAntiOn (errP lam Sig v) (Ici (1 / lam)) := fun s hs t ht hst =>
  have h0 : 0 < 1 / lam := by positivity
  rootP_strictAntiOn (coefB_pos hl hS hv) (coefC_pos hS hv) (coefA_nonneg (h0.trans_le hs))
    (coefA_nonneg (h0.trans_le ht)) (coefA_strictMonoOn hl hs ht hst)

theorem errP_inv (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) : errP lam Sig v (1 / lam) = peakP lam Sig v := by
  unfold errP
  rw [(coefA_eq_zero_iff hl (by positivity)).2 rfl, rootP_zero (coefB_pos hl hS hv)]
  unfold coefC coefB peakP
  rw [mul_assoc, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]

theorem errP_eq_peakP_iff (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) {tau : ℝ} (ht : 0 < tau) :
    errP lam Sig v tau = peakP lam Sig v ↔ tau = 1 / lam := by
  rw [← errP_inv hl hS hv]
  constructor
  · intro h
    rcases lt_trichotomy tau (1 / lam) with h1 | h1 | h1
    · exact absurd h (errP_strictMonoOn hl hS hv ⟨ht, h1.le⟩ ⟨by positivity, le_rfl⟩ h1).ne
    · exact h1
    · exact absurd h (errP_strictAntiOn hl hS hv (mem_Ici.2 le_rfl) (mem_Ici.2 h1.le) h1).ne
  · rintro rfl; rfl

theorem errP_le_peakP (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) {tau : ℝ} (ht : 0 < tau) :
    errP lam Sig v tau ≤ peakP lam Sig v := by
  rw [← errP_inv hl hS hv]
  rcases le_total tau (1 / lam) with h1 | h1
  · exact (errP_strictMonoOn hl hS hv).monotoneOn ⟨ht, h1⟩ ⟨by positivity, le_rfl⟩ h1
  · exact (errP_strictAntiOn hl hS hv).antitoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 h1) h1

theorem peakP_pos (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) : 0 < peakP lam Sig v := by unfold peakP; positivity

theorem peakP_eq_floor_form (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) :
    peakP lam Sig v = Sig / lam * v / (Sig / lam + v) := by
  unfold peakP; field_simp

theorem peakP_lt_floor (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) : peakP lam Sig v < Sig / lam := by
  unfold peakP
  rw [div_lt_div_iff₀ (by positivity) hl]
  nlinarith [mul_pos hS hS]

theorem peakP_lt_noise (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) : peakP lam Sig v < v := by
  unfold peakP
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hl (mul_pos hv hv)]

/-! ## KT-S: reciprocal transformation and logarithmic symmetry -/

theorem coefA_reciprocal (hl : 0 < lam) {tau : ℝ} (ht : 0 < tau) :
    coefA lam (1 / (lam ^ 2 * tau)) = coefA lam tau := by
  unfold coefA; field_simp; ring

theorem errP_reciprocal (hl : 0 < lam) (Sig v : ℝ) {tau : ℝ} (ht : 0 < tau) :
    errP lam Sig v (1 / (lam ^ 2 * tau)) = errP lam Sig v tau := by
  unfold errP; rw [coefA_reciprocal hl ht]

theorem errP_log_symm (hl : 0 < lam) (Sig v s : ℝ) :
    errP lam Sig v (Real.exp (-Real.log lam + s)) = errP lam Sig v (Real.exp (-Real.log lam - s)) := by
  rw [← errP_reciprocal hl Sig v (Real.exp_pos (-Real.log lam - s))]
  congr 1
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_neg (Real.log lam), Real.exp_neg s, Real.exp_log hl]
  have := (Real.exp_pos s).ne'
  field_simp

theorem errP_eq_errP_iff (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    errP lam Sig v s = errP lam Sig v t ↔ s = t ∨ s * t = 1 / lam ^ 2 := by
  constructor
  · intro h
    have hA : coefA lam s = coefA lam t :=
      (rootP_strictAntiOn (coefB_pos hl hS hv) (coefC_pos hS hv)).injOn (coefA_nonneg hs) (coefA_nonneg ht) h
    have h1 := coefA_sub (lam := lam) hs ht
    rw [hA, sub_self, eq_comm, div_eq_zero_iff, or_iff_left (mul_pos hs ht).ne', mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · left; linarith
    · right; rw [eq_div_iff (by positivity)]; linarith
  · rintro (rfl | h)
    · rfl
    · rw [← errP_reciprocal hl Sig v ht]
      congr 1
      rw [eq_div_iff (by positivity)] at h ⊢
      linarith

/-! ## KT-A: asymptotics. `~` is the limit 1 of a ratio; the ordinary limits are separate, weaker statements -/

theorem errP_ratio_formula (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) {tau : ℝ} (ht : 0 < tau) :
    errP lam Sig v tau / (2 * Real.sqrt (Sig * v * tau)) =
      2 * Real.sqrt (coefC Sig v) / (Real.sqrt tau * coefB lam Sig v +
        Real.sqrt (tau * coefB lam Sig v ^ 2 + 4 * (1 - lam * tau) ^ 2 * coefC Sig v)) := by
  have hC := coefC_pos hS hv
  have hB := coefB_pos hl hS hv
  have h1 : 2 * Real.sqrt (Sig * v * tau) = Real.sqrt (coefC Sig v) * Real.sqrt tau := by
    rw [← Real.sqrt_mul hC.le, show coefC Sig v * tau = 2 ^ 2 * (Sig * v * tau) by unfold coefC; ring,
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 ^ 2 by norm_num), Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
  have h2 : Real.sqrt (tau * coefB lam Sig v ^ 2 + 4 * (1 - lam * tau) ^ 2 * coefC Sig v) =
      Real.sqrt tau * Real.sqrt (coefB lam Sig v ^ 2 + 4 * coefA lam tau * coefC Sig v) := by
    rw [← Real.sqrt_mul ht.le]
    congr 1
    unfold coefA
    field_simp
  rw [h1, h2, ← mul_add]
  unfold errP rootP
  have hs := Real.sq_sqrt hC.le
  have hsC := (Real.sqrt_pos.2 hC).ne'
  have hst := (Real.sqrt_pos.2 ht).ne'
  have hd := (rootP_den_pos (A := coefA lam tau) (C := coefC Sig v) hB).ne'
  rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-2 * Real.sqrt tau *
    (coefB lam Sig v + Real.sqrt (coefB lam Sig v ^ 2 + 4 * coefA lam tau * coefC Sig v))) * hs

theorem tendsto_ratio_formula (lam B : ℝ) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun tau => 2 * Real.sqrt C / (Real.sqrt tau * B +
      Real.sqrt (tau * B ^ 2 + 4 * (1 - lam * tau) ^ 2 * C))) (𝓝[>] 0) (𝓝 1) := by
  have hsC := Real.sqrt_pos.2 hC
  have h4 : Real.sqrt (4 * C) = 2 * Real.sqrt C := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hd : Continuous (fun tau => Real.sqrt tau * B + Real.sqrt (tau * B ^ 2 + 4 * (1 - lam * tau) ^ 2 * C)) := by
    fun_prop
  have h0 : Real.sqrt 0 * B + Real.sqrt (0 * B ^ 2 + 4 * (1 - lam * 0) ^ 2 * C) ≠ 0 := by simp [h4, hsC.ne']
  have := (tendsto_const_nhds (x := 2 * Real.sqrt C)).div (hd.tendsto 0) h0
  simp only [Real.sqrt_zero, zero_mul, mul_zero, sub_zero, one_pow, mul_one, zero_add, h4] at this
  rw [div_self (by positivity)] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem tendsto_ratio_zero (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) :
    Tendsto (fun tau => errP lam Sig v tau / (2 * Real.sqrt (Sig * v * tau))) (𝓝[>] 0) (𝓝 1) := by
  refine (tendsto_ratio_formula lam (coefB lam Sig v) (coefC_pos hS hv)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with tau ht
  exact (errP_ratio_formula hl hS hv ht).symm

theorem tendsto_reciprocal_atTop (hl : 0 < lam) :
    Tendsto (fun tau : ℝ => 1 / (lam ^ 2 * tau)) atTop (𝓝[>] 0) := by
  have h : Tendsto (fun tau : ℝ => lam ^ 2 * tau) atTop atTop := tendsto_id.const_mul_atTop (by positivity)
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_nhdsGT_zero.comp h

theorem comparison_reciprocal (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) {tau : ℝ} (ht : 0 < tau) :
    2 * Real.sqrt (Sig * v * (1 / (lam ^ 2 * tau))) = 2 / lam * Real.sqrt (Sig * v / tau) := by
  rw [show Sig * v * (1 / (lam ^ 2 * tau)) = (1 / lam) ^ 2 * (Sig * v / tau) by field_simp,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

theorem tendsto_ratio_atTop (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) :
    Tendsto (fun tau => errP lam Sig v tau / (2 / lam * Real.sqrt (Sig * v / tau))) atTop (𝓝 1) := by
  refine ((tendsto_ratio_zero hl hS hv).comp (tendsto_reciprocal_atTop hl)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with tau ht
  simp only [Function.comp_apply]
  rw [errP_reciprocal hl Sig v ht, comparison_reciprocal hl hS hv ht]

theorem isEquivalent_zero (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) :
    Asymptotics.IsEquivalent (𝓝[>] 0) (errP lam Sig v) (fun tau => 2 * Real.sqrt (Sig * v * tau)) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).2 (tendsto_ratio_zero hl hS hv)
  filter_upwards [self_mem_nhdsWithin] with tau (ht : 0 < tau)
  have : 0 < Real.sqrt (Sig * v * tau) := Real.sqrt_pos.2 (by positivity)
  positivity

theorem isEquivalent_atTop (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) :
    Asymptotics.IsEquivalent atTop (errP lam Sig v) (fun tau => 2 / lam * Real.sqrt (Sig * v / tau)) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).2 (tendsto_ratio_atTop hl hS hv)
  filter_upwards [eventually_gt_atTop 0] with tau ht
  have : 0 < Real.sqrt (Sig * v / tau) := Real.sqrt_pos.2 (by positivity)
  positivity

theorem tendsto_errP_zero (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) :
    Tendsto (errP lam Sig v) (𝓝[>] 0) (𝓝 0) := by
  refine (isEquivalent_zero hl hS hv).symm.tendsto_nhds ?_
  have : ContinuousAt (fun tau => 2 * Real.sqrt (Sig * v * tau)) 0 := by fun_prop
  simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem tendsto_errP_atTop (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) :
    Tendsto (errP lam Sig v) atTop (𝓝 0) := by
  refine ((tendsto_errP_zero hl hS hv).comp (tendsto_reciprocal_atTop hl)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with tau ht
  exact errP_reciprocal hl Sig v ht

/-! ## KT-W: the failure window -/

theorem thrA_pos_iff (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) {r : ℝ} (hr : 0 < r) :
    0 < thrA lam Sig v r ↔ r < peakP lam Sig v := by
  unfold thrA peakP coefB coefC
  rw [div_pos_iff_of_pos_right (by positivity), lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem tau_mul (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) {r : ℝ} (hr : 0 < r) (hP : r < peakP lam Sig v) :
    tauMinus lam Sig v r * tauPlus lam Sig v r = 1 / lam ^ 2 := by
  have hA := (thrA_pos_iff hl hS hv hr).2 hP
  unfold tauMinus tauPlus
  have hs := Real.sq_sqrt (show 0 ≤ thrA lam Sig v r * (4 * lam + thrA lam Sig v r) by positivity)
  set s := Real.sqrt (thrA lam Sig v r * (4 * lam + thrA lam Sig v r))
  set a := thrA lam Sig v r
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-lam ^ 2) * hs

theorem tau_add (hl : 0 < lam) (Sig v r : ℝ) :
    tauMinus lam Sig v r + tauPlus lam Sig v r = (2 * lam + thrA lam Sig v r) / lam ^ 2 := by
  unfold tauMinus tauPlus; field_simp; ring

theorem tau_factor (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) {r : ℝ} (hr : 0 < r) (hP : r < peakP lam Sig v)
    (tau : ℝ) : lam ^ 2 * tau ^ 2 - (2 * lam + thrA lam Sig v r) * tau + 1 =
      lam ^ 2 * ((tau - tauMinus lam Sig v r) * (tau - tauPlus lam Sig v r)) := by
  have h1 := tau_mul hl hS hv hr hP
  have h2 := tau_add hl Sig v r
  rw [eq_div_iff (by positivity)] at h1 h2
  linear_combination tau * h2 - h1

theorem tau_order (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) {r : ℝ} (hr : 0 < r) (hP : r < peakP lam Sig v) :
    0 < tauMinus lam Sig v r ∧ tauMinus lam Sig v r < 1 / lam ∧ 1 / lam < tauPlus lam Sig v r := by
  have hA := (thrA_pos_iff hl hS hv hr).2 hP
  have hlt : tauMinus lam Sig v r < tauPlus lam Sig v r := by
    unfold tauMinus tauPlus
    have : 0 < Real.sqrt (thrA lam Sig v r * (4 * lam + thrA lam Sig v r)) := Real.sqrt_pos.2 (by positivity)
    gcongr
    linarith
  have hp : 0 < tauPlus lam Sig v r := by unfold tauPlus; positivity
  have hm := tau_mul hl hS hv hr hP
  have hm0 : 0 < tauMinus lam Sig v r := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hp.le
    rw [hm] at this
    exact absurd this (not_le.2 (by positivity))
  have hf := tau_factor hl hS hv hr hP (1 / lam)
  have hneg : lam ^ 2 * (1 / lam) ^ 2 - (2 * lam + thrA lam Sig v r) * (1 / lam) + 1 < 0 := by
    have : lam ^ 2 * (1 / lam) ^ 2 - (2 * lam + thrA lam Sig v r) * (1 / lam) + 1 = -(thrA lam Sig v r / lam) := by
      field_simp; ring
    rw [this]; exact neg_neg_of_pos (by positivity)
  rw [hf] at hneg
  have hneg' : (1 / lam - tauMinus lam Sig v r) * (1 / lam - tauPlus lam Sig v r) < 0 := by
    by_contra h; exact absurd hneg (not_lt.2 (mul_nonneg (by positivity) (not_lt.1 h)))
  rcases mul_neg_iff.1 hneg' with h | h
  · exact ⟨hm0, by linarith [h.1], by linarith [h.2]⟩
  · exact absurd hlt (not_lt.2 (by linarith [h.1, h.2]))

theorem tau_quadratic_iff (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) {r : ℝ} (hr : 0 < r)
    (hP : r < peakP lam Sig v) (tau : ℝ) :
    lam ^ 2 * tau ^ 2 - (2 * lam + thrA lam Sig v r) * tau + 1 = 0 ↔
      tau = tauMinus lam Sig v r ∨ tau = tauPlus lam Sig v r := by
  rw [tau_factor hl hS hv hr hP, mul_eq_zero, or_iff_right (by positivity), mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The registered quadratic at P = r, cleared: its sign is the sign of the τ-quadratic. -/
theorem quadratic_at_tolerance (lam Sig v : ℝ) {r tau : ℝ} (hr : 0 < r) (ht : 0 < tau) :
    coefA lam tau * r ^ 2 + coefB lam Sig v * r - coefC Sig v =
      r ^ 2 / tau * (lam ^ 2 * tau ^ 2 - (2 * lam + thrA lam Sig v r) * tau + 1) := by
  unfold coefA thrA; field_simp; ring

theorem errP_boundary (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) {r : ℝ} (hr : 0 < r) (hP : r < peakP lam Sig v) :
    errP lam Sig v (tauMinus lam Sig v r) = r ∧ errP lam Sig v (tauPlus lam Sig v r) = r := by
  have ho := tau_order hl hS hv hr hP
  have hp : 0 < tauPlus lam Sig v r := lt_trans (by positivity) ho.2.2
  constructor
  · refine ((errP_iff hl hS hv ho.1 hr).1 ?_).symm
    rw [quadratic_at_tolerance lam Sig v hr ho.1, (tau_quadratic_iff hl hS hv hr hP _).2 (Or.inl rfl), mul_zero]
  · refine ((errP_iff hl hS hv hp hr).1 ?_).symm
    rw [quadratic_at_tolerance lam Sig v hr hp, (tau_quadratic_iff hl hS hv hr hP _).2 (Or.inr rfl), mul_zero]

theorem failureSet_eq_Ioo (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) {r : ℝ} (hr : 0 < r)
    (hP : r < peakP lam Sig v) : failureSet lam Sig v r = Ioo (tauMinus lam Sig v r) (tauPlus lam Sig v r) := by
  have ho := tau_order hl hS hv hr hP
  have hi : 0 < 1 / lam := by positivity
  have hb := errP_boundary hl hS hv hr hP
  have hp : 1 / lam ≤ tauPlus lam Sig v r := ho.2.2.le
  ext tau
  constructor
  · rintro ⟨ht, h⟩
    constructor
    · by_contra hc
      have := (errP_strictMonoOn hl hS hv).monotoneOn ⟨ht, (not_lt.1 hc).trans ho.2.1.le⟩ ⟨ho.1, ho.2.1.le⟩ (not_lt.1 hc)
      linarith [hb.1]
    · by_contra hc
      have := (errP_strictAntiOn hl hS hv).antitoneOn (mem_Ici.2 hp) (mem_Ici.2 (hp.trans (not_lt.1 hc))) (not_lt.1 hc)
      linarith [hb.2]
  · rintro ⟨h1, h2⟩
    refine ⟨ho.1.trans h1, ?_⟩
    rcases le_total tau (1 / lam) with h | h
    · have := errP_strictMonoOn hl hS hv ⟨ho.1, ho.2.1.le⟩ ⟨ho.1.trans h1, h⟩ h1
      linarith [hb.1]
    · have := errP_strictAntiOn hl hS hv (mem_Ici.2 h) (mem_Ici.2 hp) h2
      linarith [hb.2]

/-! ## KT-E: empty failure sets -/

theorem failureSet_eq_empty (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) {r : ℝ} (hP : peakP lam Sig v ≤ r) :
    failureSet lam Sig v r = ∅ :=
  eq_empty_of_forall_notMem fun _ h => absurd h.2 (not_lt.2 ((errP_le_peakP hl hS hv h.1).trans hP))

theorem failureSet_eq_empty_iff (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) (r : ℝ) :
    failureSet lam Sig v r = ∅ ↔ peakP lam Sig v ≤ r := by
  refine ⟨fun h => ?_, failureSet_eq_empty hl hS hv⟩
  by_contra hc
  have : 1 / lam ∈ failureSet lam Sig v r := ⟨by positivity, by rw [errP_inv hl hS hv]; exact not_le.1 hc⟩
  rw [h] at this
  exact this

/-! ## KT-X: Counterexample 6.11 -/

theorem failureSet_isWindow (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) {r : ℝ} (hr : 0 < r)
    (hP : r < peakP lam Sig v) : IsWindow (failureSet lam Sig v r) :=
  have ho := tau_order hl hS hv hr hP
  ⟨_, _, ho.1, ho.2.1.trans ho.2.2, failureSet_eq_Ioo hl hS hv hr hP⟩

theorem failureSet_isWindow_iff (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) {r : ℝ} (hr : 0 < r) :
    IsWindow (failureSet lam Sig v r) ↔ r < peakP lam Sig v := by
  refine ⟨?_, failureSet_isWindow hl hS hv hr⟩
  rintro ⟨a, b, -, hab, h⟩
  by_contra hc
  rw [failureSet_eq_empty hl hS hv (not_lt.1 hc)] at h
  exact (nonempty_Ioo.2 hab).ne_empty h.symm

theorem failureSet_floor_empty (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) {r : ℝ} (hF : Sig / lam ≤ r) :
    failureSet lam Sig v r = ∅ :=
  failureSet_eq_empty hl hS hv ((peakP_lt_floor hl hS hv).le.trans hF)

end Param

theorem failureSet_example : failureSet 1 1 1 (4 / 9) = Ioo (1 / 4) 4 := by
  have hs : Real.sqrt (9 / 4 * (4 * 1 + 9 / 4)) = 15 / 4 := by
    rw [show (9 / 4 * (4 * 1 + 9 / 4) : ℝ) = (15 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hA : thrA 1 1 1 (4 / 9) = 9 / 4 := by unfold thrA coefB coefC; norm_num
  rw [failureSet_eq_Ioo one_pos one_pos one_pos (by norm_num) (by unfold peakP; norm_num)]
  unfold tauMinus tauPlus
  rw [hA, hs]
  norm_num

theorem not_never_window :
    ¬ ∀ lam Sig v r : ℝ, 0 < lam → 0 < Sig → 0 < v → 0 < r → ¬ IsWindow (failureSet lam Sig v r) := fun h =>
  h 1 1 1 (4 / 9) one_pos one_pos one_pos (by norm_num)
    (failureSet_isWindow one_pos one_pos one_pos (by norm_num) (by unfold peakP; norm_num))

end RLT.KF002
