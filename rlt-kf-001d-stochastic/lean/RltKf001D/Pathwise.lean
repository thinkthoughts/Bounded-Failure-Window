/-
RLT-KF-001D: the integral equation `x(t) = x₀ - a ∫₀ᵗ x du + m(t)` for one continuous driving path `m`.
No probability here. Row identifiers: REGISTRATION.md.
-/
import Mathlib

namespace RLT.KF001D

open MeasureTheory Set Filter Topology
open scoped NNReal

/-- The integral of a path over `[0, t]`. Paths are indexed by `ℝ≥0`; `Real.toNNReal` is the identity on the domain of integration. -/
noncomputable def cint (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ u in (0 : ℝ)..t, x u.toNNReal

/-- The exponentially weighted integral `∫₀ᵗ e^{-a(t-u)} m(u) du`. -/
noncomputable def wint (a : ℝ) (m : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ u in (0 : ℝ)..t, Real.exp (-a * (t - u)) * m u.toNNReal

/-- `x` is a continuous solution of `x(t) = x₀ - a ∫₀ᵗ x du + m(t)`, `t ≥ 0`. -/
structure IsSol (a x₀ : ℝ) (m x : ℝ≥0 → ℝ) : Prop where
  cont : Continuous x
  eqn : ∀ t : ℝ≥0, x t = x₀ - a * cint x t + m t

/-- The mild formula `e^{-at} x₀ + m(t) - a ∫₀ᵗ e^{-a(t-u)} m(u) du`: the integral `∫₀ᵗ e^{-a(t-u)} dm(u)` by parts. -/
noncomputable def mild (a x₀ : ℝ) (m : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  Real.exp (-a * t) * x₀ + (m t - a * wint a m t)

variable {a x₀ : ℝ} {m x : ℝ≥0 → ℝ}

theorem wint_eq (a : ℝ) (m : ℝ≥0 → ℝ) (t : ℝ≥0) :
    wint a m t = Real.exp (-a * t) * ∫ u in (0 : ℝ)..t, Real.exp (a * u) * m u.toNNReal := by
  rw [wint, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem continuous_wint (hm : Continuous m) : Continuous (wint a m) := by
  have h : Continuous fun u : ℝ => Real.exp (a * u) * m u.toNNReal := by fun_prop
  have h2 : Continuous fun t : ℝ => ∫ u in (0 : ℝ)..t, Real.exp (a * u) * m u.toNNReal :=
    intervalIntegral.continuous_primitive (fun _ _ => h.intervalIntegrable _ _) 0
  have h3 : wint a m = fun t : ℝ≥0 => Real.exp (-a * t) * ∫ u in (0 : ℝ)..t, Real.exp (a * u) * m u.toNNReal :=
    funext (wint_eq a m)
  rw [h3]
  exact (by fun_prop : Continuous fun t : ℝ≥0 => Real.exp (-a * t)).mul (h2.comp NNReal.continuous_coe)

theorem continuous_mild (hm : Continuous m) : Continuous (mild a x₀ m) :=
  ((by fun_prop : Continuous fun t : ℝ≥0 => Real.exp (-a * t)).mul continuous_const).add
    (hm.sub (continuous_const.mul (continuous_wint hm)))

theorem hasDerivAt_exp_mul (b s : ℝ) : HasDerivAt (fun s => Real.exp (b * s)) (b * Real.exp (b * s)) s := by
  have h := ((hasDerivAt_id s).const_mul b).exp
  simp only [id, mul_one] at h
  rwa [mul_comm] at h

theorem hasDerivAt_primitive {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, f u) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

theorem exp_neg_mul_exp (a s : ℝ) : Real.exp (-a * s) * Real.exp (a * s) = 1 := by
  rw [← Real.exp_add]
  simp

/-- Auxiliary: the constant part of `∫₀ˢ e^{au} (x₀ + m(u)) du`. -/
theorem integral_split (hm : Continuous m) (s : ℝ) :
    a * ∫ u in (0 : ℝ)..s, Real.exp (a * u) * (x₀ + m u.toNNReal)
      = (Real.exp (a * s) - 1) * x₀ + a * ∫ u in (0 : ℝ)..s, Real.exp (a * u) * m u.toNNReal := by
  have hc : Continuous fun u : ℝ => Real.exp (a * u) * m u.toNNReal := by fun_prop
  have h3 : ∫ u in (0 : ℝ)..s, Real.exp (a * u) * (x₀ + m u.toNNReal)
      = (∫ u in (0 : ℝ)..s, Real.exp (a * u) * x₀) + ∫ u in (0 : ℝ)..s, Real.exp (a * u) * m u.toNNReal := by
    rw [← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun u : ℝ => Real.exp (a * u) * x₀).intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun u _ => by ring
  have h4 : a * ∫ u in (0 : ℝ)..s, Real.exp (a * u) * x₀ = (Real.exp (a * s) - 1) * x₀ := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr
      (g := fun u => a * Real.exp (a * u) * x₀) fun u _ => by ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => (hasDerivAt_exp_mul a u).mul_const x₀)
      ((by fun_prop : Continuous fun u : ℝ => a * Real.exp (a * u) * x₀).intervalIntegrable _ _)]
    simp
    ring
  rw [h3, mul_add, h4]

/-- Auxiliary: `∫₀ᵗ e^{-a(t-u)} (x₀ + m(u)) du` integrates the mild formula. -/
theorem cint_mild (hm : Continuous m) (t : ℝ≥0) :
    cint (mild a x₀ m) t = Real.exp (-a * t) * ∫ u in (0 : ℝ)..t, Real.exp (a * u) * (x₀ + m u.toNNReal) := by
  have hc : Continuous fun u : ℝ => Real.exp (a * u) * (x₀ + m u.toNNReal) := by fun_prop
  have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt
      (fun s => Real.exp (-a * s) * ∫ u in (0 : ℝ)..s, Real.exp (a * u) * (x₀ + m u.toNNReal)) (mild a x₀ m s.toNNReal) s := by
    intro s hs
    have hs0 : 0 ≤ s := by
      rw [uIcc_of_le t.coe_nonneg] at hs
      exact hs.1
    refine ((hasDerivAt_exp_mul (-a) s).mul (hasDerivAt_primitive hc s)).congr_deriv ?_
    rw [mild, wint_eq, Real.coe_toNNReal s hs0]
    linear_combination (x₀ + m s.toNNReal) * exp_neg_mul_exp a s - Real.exp (-a * s) * integral_split (a := a) (x₀ := x₀) hm s
      - x₀ * exp_neg_mul_exp a s
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_mild hm).comp continuous_real_toNNReal).intervalIntegrable _ _)
  rw [cint, this]
  simp

/-- KD-W1. The mild formula solves the integral equation, for every real `a`. -/
theorem mild_isSol (hm : Continuous m) : IsSol a x₀ m (mild a x₀ m) where
  cont := continuous_mild hm
  eqn t := by
    rw [cint_mild hm, mild, wint_eq]
    linear_combination Real.exp (-a * t) * integral_split (a := a) (x₀ := x₀) hm t + x₀ * exp_neg_mul_exp a t

/-- KD-W2. The mild formula is the only continuous solution. -/
theorem IsSol.eq_mild (h : IsSol a x₀ m x) (hm : Continuous m) (t : ℝ≥0) : x t = mild a x₀ m t := by
  have hx : Continuous fun u : ℝ => x u.toNNReal := h.cont.comp continuous_real_toNNReal
  have key : cint x t = Real.exp (-a * t) * ∫ u in (0 : ℝ)..t, Real.exp (a * u) * (x₀ + m u.toNNReal) := by
    let Y : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, x u.toNNReal
    have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun s => Real.exp (a * s) * Y s) (Real.exp (a * s) * (x₀ + m s.toNNReal)) s := by
      intro s hs
      have hs0 : 0 ≤ s := by
        rw [uIcc_of_le t.coe_nonneg] at hs
        exact hs.1
      refine ((hasDerivAt_exp_mul a s).mul (hasDerivAt_primitive hx s)).congr_deriv ?_
      have he := h.eqn s.toNNReal
      simp only [cint, Real.coe_toNNReal s hs0] at he
      rw [he]
      ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ => Real.exp (a * s) * (x₀ + m s.toNNReal)).intervalIntegrable _ _)
    rw [hi]
    simp only [Y, intervalIntegral.integral_same, mul_zero, sub_zero, cint]
    rw [← mul_assoc, ← Real.exp_add]
    simp
  rw [h.eqn t, (mild_isSol (a := a) (x₀ := x₀) hm).eqn t, cint_mild hm, key]

/-- KD-V3, second part. Two solutions with the same driving path differ by `e^{-at}` times the initial difference. -/
theorem IsSol.sub_eq {x₀' : ℝ} {x' : ℝ≥0 → ℝ} (h : IsSol a x₀ m x) (h' : IsSol a x₀' m x') (hm : Continuous m) (t : ℝ≥0) :
    x t - x' t = Real.exp (-a * t) * (x₀ - x₀') := by
  rw [h.eq_mild hm, h'.eq_mild hm, mild, mild]
  ring

/-- Auxiliary: the mild formula at `t` depends on the driving path only on `[0, t]`. -/
theorem mild_congr {m' : ℝ≥0 → ℝ} {t : ℝ≥0} (h : ∀ u ≤ t, m u = m' u) : mild a x₀ m t = mild a x₀ m' t := by
  have : wint a m t = wint a m' t := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le t.coe_nonneg] at hu
    simp only [h u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)]
  rw [mild, mild, this, h t le_rfl]

end RLT.KF001D
