/-
RLT-KF-001C: partial derivatives and optimal envelope of the Normal Form, over the real numbers.

Source: Holder, chapter 3 (sections 3.2 and 3.4, Proposition 3.5, Lemma 3.6) and section 4.1,
thesis/Thesis_Draft_full.md at commit 99ff3d16c88d8a65b24cc32129a87c2230d97be3.
Row identifiers (KF-C...) are those of rlt-kf-001c/REGISTRATION.md and CORRESPONDENCE.md.

The five definitions of 001B (`floorVar`, `variance`, `nu`, `q`, `V`) are imported, not repeated.
Boundary. Every theorem is exact real algebra or real analysis about the printed formulas. Nothing here
mentions a random process, the Riccati equation as a statement about covariances, or optimality over
estimators other than constant gains in the printed formula.
-/
import RltKf001.NormalForm
import RltKf001.NegativeControls

namespace RLT.KF001C

open RLT.KF001 Set Filter Topology

/-! ## Definitions -/

/-- KF-CD-dq. The printed `∂𝒱/∂q = ν(νq² + 4q − 4) / (2(νq + 2)²)`. -/
noncomputable def dVdq (n x : ℝ) : ℝ := n * (n * x ^ 2 + 4 * x - 4) / (2 * (n * x + 2) ^ 2)

/-- KF-CD-dn. The printed `∂𝒱/∂ν = q(q − 2) / (νq + 2)²`. -/
noncomputable def dVdnu (n x : ℝ) : ℝ := x * (x - 2) / (n * x + 2) ^ 2

/-- KF-CD-q⋆. The printed `q⋆(ν) = 2 / (1 + √(1 + ν))`. -/
noncomputable def qStar (n : ℝ) : ℝ := 2 / (1 + Real.sqrt (1 + n))

/-- KF-CD-p. The printed `σ⋆² = p = 2Σ / (λ + √(λ² + 2ΣΠ))`. -/
noncomputable def sigStar (lam Sig Pi : ℝ) : ℝ := 2 * Sig / (lam + Real.sqrt (lam ^ 2 + 2 * Sig * Pi))

/-- KF-CD-G⋆. The printed `G⋆ = −λ + √(λ² + 2ΣΠ)`. -/
noncomputable def gStar (lam Sig Pi : ℝ) : ℝ := -lam + Real.sqrt (lam ^ 2 + 2 * Sig * Pi)

/-- KF-CD-dG. The printed `∂σ²/∂G = (G² + 2λG − 2ΣΠ) / (2Π(λ + G)²)`. -/
noncomputable def dVardG (lam Sig Pi G : ℝ) : ℝ :=
  (G ^ 2 + 2 * lam * G - 2 * Sig * Pi) / (2 * Pi * (lam + G) ^ 2)

/-! ## Derivatives (KF-CD1 to KF-CD3) -/

section Derivatives

variable {n x : ℝ}

/-- On the registered domain `ν > 0, q ≥ 0` the derivative denominator is positive. -/
theorem den_pos (hn : 0 < n) (hx : 0 ≤ x) : 0 < n * x + 2 := by positivity

/-- KF-CD1g (derived). `∂𝒱/∂q` wherever `νq + 2 ≠ 0`. -/
theorem hasDerivAt_V_q_of_ne (h : n * x + 2 ≠ 0) : HasDerivAt (fun y => V n y) (dVdq n x) x := by
  have hd : 1 + n * x / 2 ≠ 0 := fun h' => h (by linarith)
  have h1 : HasDerivAt (fun y : ℝ => 1 + n * y ^ 2 / 4) (n * (2 * x) / 4) x := by
    have := (((hasDerivAt_pow 2 x).const_mul n).div_const 4).const_add 1
    convert this using 1
    push_cast
    ring
  have h2 : HasDerivAt (fun y : ℝ => 1 + n * y / 2) (n / 2) x :=
    ((((hasDerivAt_id x).const_mul n).div_const 2).const_add 1).congr_deriv (by ring)
  refine (h1.div h2 hd).congr_deriv ?_
  rw [show 1 + n * x / 2 = (n * x + 2) / 2 by ring, show 1 + n * x ^ 2 / 4 = (4 + n * x ^ 2) / 4 by ring]
  unfold dVdq
  field_simp
  ring

/-- KF-CD1. Section 3.2: `∂𝒱/∂q` on the registered domain. -/
theorem hasDerivAt_V_q (hn : 0 < n) (hx : 0 ≤ x) : HasDerivAt (fun y => V n y) (dVdq n x) x :=
  hasDerivAt_V_q_of_ne (den_pos hn hx).ne'

/-- KF-CD2g (derived). `∂𝒱/∂ν` wherever `νq + 2 ≠ 0`. -/
theorem hasDerivAt_V_nu_of_ne (h : n * x + 2 ≠ 0) : HasDerivAt (fun m => V m x) (dVdnu n x) n := by
  have hd : 1 + n * x / 2 ≠ 0 := fun h' => h (by linarith)
  have h1 : HasDerivAt (fun m : ℝ => 1 + m * x ^ 2 / 4) (x ^ 2 / 4) n :=
    ((((hasDerivAt_id n).mul_const (x ^ 2)).div_const 4).const_add 1).congr_deriv (by ring)
  have h2 : HasDerivAt (fun m : ℝ => 1 + m * x / 2) (x / 2) n :=
    ((((hasDerivAt_id n).mul_const x).div_const 2).const_add 1).congr_deriv (by ring)
  refine (h1.div h2 hd).congr_deriv ?_
  rw [show 1 + n * x / 2 = (n * x + 2) / 2 by ring, show 1 + n * x ^ 2 / 4 = (4 + n * x ^ 2) / 4 by ring]
  unfold dVdnu
  field_simp
  ring

/-- KF-CD2. Section 3.2: `∂𝒱/∂ν` on the registered domain. -/
theorem hasDerivAt_V_nu (hn : 0 < n) (hx : 0 ≤ x) : HasDerivAt (fun m => V m x) (dVdnu n x) n :=
  hasDerivAt_V_nu_of_ne (den_pos hn hx).ne'

/-- KF-CD3. The Task 14 form of `∂𝒱/∂q` is the thesis form, for all real `ν, q`. -/
theorem dVdq_task14 (n x : ℝ) :
    dVdq n x = n * (n * x ^ 2 / 4 + x - 1) / (2 * (1 + n * x / 2) ^ 2) := by
  unfold dVdq
  by_cases h : n * x + 2 = 0
  · have h' : 1 + n * x / 2 = 0 := by linarith
    simp [h, h']
  · rw [show 1 + n * x / 2 = (n * x + 2) / 2 by ring]
    field_simp
    ring

/-- KF-CD3. The Task 14 form of `∂𝒱/∂ν` is the thesis form, for all real `ν, q`. -/
theorem dVdnu_task14 (n x : ℝ) : dVdnu n x = x * (x - 2) / (4 * (1 + n * x / 2) ^ 2) := by
  unfold dVdnu
  by_cases h : n * x + 2 = 0
  · have h' : 1 + n * x / 2 = 0 := by linarith
    simp [h, h']
  · rw [show 1 + n * x / 2 = (n * x + 2) / 2 by ring]
    field_simp
    ring

end Derivatives

/-! ## The root `q⋆` (KF-CS4, KF-CS5, KF-CB1, KF-CB3) -/

section Root

variable {n : ℝ}

theorem sqrt_one_add_sq (hn : 0 ≤ n) : Real.sqrt (1 + n) ^ 2 = 1 + n := Real.sq_sqrt (by linarith)

theorem one_lt_sqrt_one_add (hn : 0 < n) : 1 < Real.sqrt (1 + n) := by
  have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) < 1 + n)
  rwa [Real.sqrt_one] at this

/-- KF-CB1. `0 < q⋆`. -/
theorem qStar_pos (hn : 0 ≤ n) : 0 < qStar n := by
  unfold qStar
  positivity

/-- KF-CB1. `q⋆ < 1`. -/
theorem qStar_lt_one (hn : 0 < n) : qStar n < 1 := by
  have := one_lt_sqrt_one_add hn
  unfold qStar
  rw [div_lt_one (by positivity)]
  linarith

/-- KF-CB1. The optimal filter sits at least a factor of 2 below the crossing line: `2q⋆ < 2`. -/
theorem two_mul_qStar_lt_two (hn : 0 < n) : 2 * qStar n < 2 := by
  linarith [qStar_lt_one hn]

/-- `q⋆` solves `νq² + 4q − 4 = 0`. -/
theorem qStar_root (hn : 0 ≤ n) : n * qStar n ^ 2 + 4 * qStar n - 4 = 0 := by
  have hs := sqrt_one_add_sq hn
  have hs0 := Real.sqrt_nonneg (1 + n)
  have hd : 1 + Real.sqrt (1 + n) ≠ 0 := by positivity
  unfold qStar
  field_simp
  nlinarith [hs]

/-- KF-CS5. Section 3.4: `νq⋆²/4 = 1 − q⋆`. -/
theorem qStar_relation (hn : 0 ≤ n) : n * qStar n ^ 2 / 4 = 1 - qStar n := by
  linarith [qStar_root hn]

/-- KF-CS4. The form in the proof of Proposition 3.5 and in Task 14: `q⋆ = 2(√(1 + ν) − 1)/ν`. -/
theorem qStar_eq_proof_form (hn : 0 < n) : qStar n = 2 * (Real.sqrt (1 + n) - 1) / n := by
  have hs := sqrt_one_add_sq hn.le
  have hs0 := Real.sqrt_nonneg (1 + n)
  unfold qStar
  rw [div_eq_div_iff (by positivity) hn.ne']
  nlinarith [hs]

/-- KF-CB3. Boundary `ν = 0`: `q⋆(0) = 1`. -/
@[simp] theorem qStar_zero : qStar 0 = 1 := by
  norm_num [qStar]

/-- KF-CB3. `q⋆` decreases strictly on `ν ≥ 0`. -/
theorem qStar_strictAntiOn : StrictAntiOn qStar (Ici 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) ≤ 1 + a := by simp only [mem_Ici] at ha; linarith
  have hsab : Real.sqrt (1 + a) < Real.sqrt (1 + b) := Real.sqrt_lt_sqrt ha' (by linarith)
  have h0 := Real.sqrt_nonneg (1 + a)
  unfold qStar
  apply div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)

/-- KF-CB3. `q⋆ → 1` as `ν → 0⁺`. -/
theorem tendsto_qStar_zero : Tendsto qStar (𝓝[>] 0) (𝓝 1) := by
  have hc : Tendsto (fun m : ℝ => 2 / (1 + Real.sqrt (1 + m))) (𝓝 0)
      (𝓝 (2 / (1 + Real.sqrt (1 + 0)))) := by
    apply Tendsto.div tendsto_const_nhds
    · exact tendsto_const_nhds.add ((tendsto_const_nhds.add tendsto_id).sqrt)
    · positivity
  have h1 : (2 : ℝ) / (1 + Real.sqrt (1 + 0)) = 1 := by norm_num
  rw [h1] at hc
  exact hc.mono_left nhdsWithin_le_nhds

/-- KF-CB3. `q⋆ → 0` as `ν → ∞`. -/
theorem tendsto_qStar_atTop : Tendsto qStar atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℝ => 1 + Real.sqrt (1 + m)) atTop atTop :=
    tendsto_atTop_add_const_left _ 1
      (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id))
  exact tendsto_const_nhds.div_atTop h

end Root

/-! ## Stationary points (KF-CS1 to KF-CS3, KF-CS6 to KF-CS8) -/

section Stationary

variable {n x : ℝ}

/-- `νq² + 4q − 4 = (q − q⋆)(ν(q + q⋆) + 4)`. -/
theorem quadratic_factor (hn : 0 ≤ n) :
    n * x ^ 2 + 4 * x - 4 = (x - qStar n) * (n * (x + qStar n) + 4) := by
  have := qStar_root hn
  linear_combination this

/-- KF-CS1. Section 3.4: `∂𝒱/∂q = 0` exactly where `νq² + 4q − 4 = 0`. -/
theorem dVdq_eq_zero_iff_quadratic (hn : 0 < n) (hx : 0 ≤ x) :
    dVdq n x = 0 ↔ n * x ^ 2 + 4 * x - 4 = 0 := by
  have hd := (den_pos hn hx).ne'
  unfold dVdq
  rw [div_eq_zero_iff]
  simp [hn.ne', hd]

/-- KF-CS2. Section 3.4: the quadratic has exactly one nonnegative root, `q⋆`. -/
theorem quadratic_eq_zero_iff (hn : 0 < n) (hx : 0 ≤ x) :
    n * x ^ 2 + 4 * x - 4 = 0 ↔ x = qStar n := by
  have hq := qStar_pos hn.le
  rw [quadratic_factor hn.le, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact h
    · nlinarith
  · intro h
    exact Or.inl h

/-- KF-CS3. Section 3.4: on the registered domain `∂𝒱/∂q` vanishes at `q⋆` and nowhere else. -/
theorem dVdq_eq_zero_iff (hn : 0 < n) (hx : 0 ≤ x) : dVdq n x = 0 ↔ x = qStar n :=
  (dVdq_eq_zero_iff_quadratic hn hx).trans (quadratic_eq_zero_iff hn hx)

/-- `∂𝒱/∂q = c · (q − q⋆)` with `c > 0` on the registered domain. -/
theorem dVdq_eq_mul (hn : 0 ≤ n) :
    dVdq n x = n * (n * (x + qStar n) + 4) / (2 * (n * x + 2) ^ 2) * (x - qStar n) := by
  unfold dVdq
  rw [quadratic_factor hn]
  ring

theorem dVdq_coeff_pos (hn : 0 < n) (hx : 0 ≤ x) :
    0 < n * (n * (x + qStar n) + 4) / (2 * (n * x + 2) ^ 2) := by
  have := qStar_pos hn.le
  have := den_pos hn hx
  positivity

/-- KF-CS6 (derived). `∂𝒱/∂q < 0` exactly below `q⋆`. -/
theorem dVdq_neg_iff (hn : 0 < n) (hx : 0 ≤ x) : dVdq n x < 0 ↔ x < qStar n := by
  rw [dVdq_eq_mul hn.le, mul_neg_iff]
  have hc := dVdq_coeff_pos hn hx
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inl ⟨hc, by linarith⟩

/-- KF-CS6 (derived). `∂𝒱/∂q > 0` exactly above `q⋆`. -/
theorem dVdq_pos_iff (hn : 0 < n) (hx : 0 ≤ x) : 0 < dVdq n x ↔ qStar n < x := by
  rw [dVdq_eq_mul hn.le]
  have hc := dVdq_coeff_pos hn hx
  constructor
  · intro h
    by_contra hle
    have : n * (n * (x + qStar n) + 4) / (2 * (n * x + 2) ^ 2) * (x - qStar n) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith [not_lt.mp hle])
    linarith
  · intro h
    exact mul_pos hc (by linarith)

/-- KF-CS7 (derived). `∂𝒱/∂ν` vanishes exactly at `q = 0` and `q = 2`. -/
theorem dVdnu_eq_zero_iff (hn : 0 < n) (hx : 0 ≤ x) : dVdnu n x = 0 ↔ x = 0 ∨ x = 2 := by
  have hd := (den_pos hn hx).ne'
  unfold dVdnu
  rw [div_eq_zero_iff]
  simp [hd, sub_eq_zero]

/-- KF-CS7 (derived). `∂𝒱/∂ν > 0` exactly for `q > 2`. -/
theorem dVdnu_pos_iff (hn : 0 < n) (hx : 0 ≤ x) : 0 < dVdnu n x ↔ 2 < x := by
  have hd := den_pos hn hx
  unfold dVdnu
  rw [div_pos_iff_of_pos_right (by positivity)]
  constructor
  · intro h
    by_contra hle
    have : x * (x - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx (by linarith [not_lt.mp hle])
    linarith
  · intro h
    exact mul_pos (by linarith) (by linarith)

/-- KF-CS7 (derived). `∂𝒱/∂ν < 0` exactly for `0 < q < 2`. -/
theorem dVdnu_neg_iff (hn : 0 < n) (hx : 0 ≤ x) : dVdnu n x < 0 ↔ 0 < x ∧ x < 2 := by
  have hd := den_pos hn hx
  unfold dVdnu
  rw [div_neg_iff]
  constructor
  · rintro (⟨h, h2⟩ | ⟨h, h2⟩)
    · have := sq_nonneg (n * x + 2)
      linarith
    · rcases hx.lt_or_eq with hx' | hx'
      · exact ⟨hx', by nlinarith⟩
      · subst hx'; simp at h
  · rintro ⟨h0, h2⟩
    exact Or.inr ⟨mul_neg_of_pos_of_neg h0 (by linarith), by positivity⟩

/-- KF-CS8 (derived). For `ν > 0, q > 0` the two partial derivatives never vanish together. -/
theorem no_joint_stationary (hn : 0 < n) (hx : 0 < x) : ¬ (dVdq n x = 0 ∧ dVdnu n x = 0) := by
  rintro ⟨h1, h2⟩
  have e := (dVdq_eq_zero_iff hn hx.le).1 h1
  have hq := qStar_lt_one hn
  rcases (dVdnu_eq_zero_iff hn hx.le).1 h2 with h | h <;> linarith

end Stationary

/-! ## Envelope, minimum and monotonicity (KF-CE1 to KF-CE3, KF-CM1 to KF-CM3, KF-CB2, KF-CB4) -/

section Envelope

variable {n x : ℝ}

/-- KF-CE2. The intermediate step of section 3.4: `𝒱⋆ = (2 − q⋆)/(1 + νq⋆/2)`. -/
theorem V_qStar_step (hn : 0 ≤ n) : V n (qStar n) = (2 - qStar n) / (1 + n * qStar n / 2) := by
  unfold V
  rw [show 1 + n * qStar n ^ 2 / 4 = 2 - qStar n by linarith [qStar_relation hn]]

/-- KF-CE1. Section 3.4: the envelope identity `𝒱(ν, q⋆) = q⋆`. -/
theorem V_qStar (hn : 0 ≤ n) : V n (qStar n) = qStar n := by
  have hs := sqrt_one_add_sq hn
  have hs0 := Real.sqrt_nonneg (1 + n)
  set s := Real.sqrt (1 + n) with hsdef
  have hs1 : 1 ≤ s := by
    have := Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + n)
    rwa [Real.sqrt_one] at this
  have hden : 1 + n * qStar n / 2 = s := by
    unfold qStar
    rw [← hsdef]
    field_simp
    nlinarith [hs]
  rw [V_qStar_step hn, hden]
  unfold qStar
  rw [← hsdef]
  field_simp
  ring

/-- KF-CB2 (derived). The optimum lies strictly below the floor. -/
theorem V_qStar_lt_one (hn : 0 < n) : V n (qStar n) < 1 := by
  rw [V_qStar hn.le]
  exact qStar_lt_one hn

/-- `𝒱 = (4 + νq²)/(2(νq + 2))`, for all real `ν, q` (both sides read `a/0 = 0`). -/
theorem V_eq' (n x : ℝ) : V n x = (4 + n * x ^ 2) / (2 * (n * x + 2)) := by
  unfold V
  rw [show 1 + n * x ^ 2 / 4 = (4 + n * x ^ 2) / 4 by ring, show 1 + n * x / 2 = (n * x + 2) / 2 by ring,
    div_div_div_eq]
  by_cases h : n * x + 2 = 0
  · simp [h]
  · field_simp
    ring

/-- The difference of two points on one section. -/
theorem V_sub_V (hx : n * x + 2 ≠ 0) {y : ℝ} (hy : n * y + 2 ≠ 0) :
    V n x - V n y = n * (x - y) * (n * x * y + 2 * (x + y) - 4) / (2 * (n * x + 2) * (n * y + 2)) := by
  rw [V_eq', V_eq']
  field_simp
  ring

/-- KF-CM1. Section 3.4 and Lemma 3.6: `𝒱` strictly decreasing in `q` on `[0, q⋆]`. -/
theorem V_strictAntiOn (hn : 0 < n) : StrictAntiOn (V n) (Icc 0 (qStar n)) := by
  intro x hx y hy hxy
  obtain ⟨hx0, hxq⟩ := hx
  obtain ⟨hy0, hyq⟩ := hy
  have hq := qStar_pos hn.le
  have hr := qStar_root hn.le
  have hdx := den_pos hn hx0
  have hdy := den_pos hn hy0
  have hxy' : x * y ≤ qStar n * qStar n := mul_le_mul hxq hyq hy0 hq.le
  have hneg : n * x * y + 2 * (x + y) - 4 < 0 := by nlinarith
  have hdiff := V_sub_V hdx.ne' hdy.ne' (n := n)
  have : 0 < V n x - V n y := by
    rw [hdiff]
    apply div_pos _ (by positivity)
    have : n * (x - y) < 0 := mul_neg_of_pos_of_neg hn (by linarith)
    nlinarith
  linarith

/-- KF-CM2. Section 3.4 and Lemma 3.6: `𝒱` strictly increasing in `q` on `[q⋆, ∞)`. -/
theorem V_strictMonoOn (hn : 0 < n) : StrictMonoOn (V n) (Ici (qStar n)) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  have hq := qStar_pos hn.le
  have hr := qStar_root hn.le
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hdx := den_pos hn hx0
  have hdy := den_pos hn hy0
  have hxy' : qStar n * qStar n ≤ x * y := mul_le_mul hx hy hq.le hx0
  have hpos : 0 < n * y * x + 2 * (y + x) - 4 := by nlinarith
  have hdiff := V_sub_V hdy.ne' hdx.ne' (n := n)
  have : 0 < V n y - V n x := by
    rw [hdiff]
    apply div_pos _ (by positivity)
    exact mul_pos (mul_pos hn (by linarith)) hpos
  linarith

/-- KF-CE3. `q⋆` minimises the section over `q ≥ 0`. -/
theorem V_qStar_le (hn : 0 < n) (hx : 0 ≤ x) : V n (qStar n) ≤ V n x := by
  have hq := qStar_pos hn.le
  rcases le_total x (qStar n) with h | h
  · exact (V_strictAntiOn hn).antitoneOn ⟨hx, h⟩ ⟨hq.le, le_rfl⟩ h
  · exact (V_strictMonoOn hn).monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 h) h

/-- KF-CE3. The minimum is strict away from `q⋆`. -/
theorem V_qStar_lt (hn : 0 < n) (hx : 0 ≤ x) (hne : x ≠ qStar n) : V n (qStar n) < V n x := by
  have hq := qStar_pos hn.le
  rcases lt_or_gt_of_ne hne with h | h
  · exact (V_strictAntiOn hn) ⟨hx, h.le⟩ ⟨hq.le, le_rfl⟩ h
  · exact (V_strictMonoOn hn) (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h

/-- KF-CE3. `IsMinOn` form. -/
theorem V_isMinOn (hn : 0 < n) : IsMinOn (V n) (Ici 0) (qStar n) :=
  isMinOn_iff.2 fun _ hx => V_qStar_le hn hx

/-- KF-CE3. The admissible minimiser is unique. -/
theorem V_eq_min_iff (hn : 0 < n) (hx : 0 ≤ x) : V n x = V n (qStar n) ↔ x = qStar n := by
  constructor
  · intro h
    by_contra hne
    exact (V_qStar_lt hn hx hne).ne' h
  · rintro rfl
    rfl

/-- The difference of two values of `ν` at one `q`. -/
theorem V_sub_V_nu {m : ℝ} (hn : n * x + 2 ≠ 0) (hm : m * x + 2 ≠ 0) :
    V n x - V m x = x * (n - m) * (x - 2) / ((n * x + 2) * (m * x + 2)) := by
  have h1 : 2 * (n * x + 2) ≠ 0 := mul_ne_zero two_ne_zero hn
  have h2 : 2 * (m * x + 2) ≠ 0 := mul_ne_zero two_ne_zero hm
  rw [V_eq', V_eq', div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero hn hm)]
  ring

/-- KF-CM3. Section 3.4: at constant `q > 2`, `𝒱` rises strictly with `ν`. -/
theorem V_nu_strictMonoOn (hx : 2 < x) : StrictMonoOn (fun m => V m x) (Ioi 0) := by
  intro a ha b hb hab
  simp only [mem_Ioi] at ha hb
  have hda := den_pos ha (by linarith : (0 : ℝ) ≤ x)
  have hdb := den_pos hb (by linarith : (0 : ℝ) ≤ x)
  have : 0 < V b x - V a x := by
    rw [V_sub_V_nu hdb.ne' hda.ne']
    apply div_pos _ (by positivity)
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  simp only
  linarith

/-- KF-CM3. Section 3.4: at constant `0 < q < 2`, `𝒱` falls strictly with `ν`. -/
theorem V_nu_strictAntiOn (hx0 : 0 < x) (hx2 : x < 2) : StrictAntiOn (fun m => V m x) (Ioi 0) := by
  intro a ha b hb hab
  simp only [mem_Ioi] at ha hb
  have hda := den_pos ha hx0.le
  have hdb := den_pos hb hx0.le
  have : 0 < V a x - V b x := by
    rw [V_sub_V_nu hda.ne' hdb.ne']
    apply div_pos _ (by positivity)
    have : x * (a - b) < 0 := mul_neg_of_pos_of_neg hx0 (by linarith)
    nlinarith
  simp only
  linarith

/-- KF-CM3. At `q = 0` and `q = 2` the value is the floor for every `ν > 0` (001B `V_zero`, `V_two`). -/
theorem V_nu_const (hn : 0 < n) (hx : x = 0 ∨ x = 2) : V n x = 1 := by
  rcases hx with rfl | rfl
  · exact V_zero n
  · exact V_two hn

/-- KF-CB4. Section 4.1: at `q = 0` the slope is `−ν/2`, so `q = 0` is no stationary point. -/
theorem dVdq_zero (n : ℝ) : dVdq n 0 = -n / 2 := by
  unfold dVdq
  ring

/-- KF-CB4. Section 4.1: the section grows without bound. -/
theorem tendsto_V_atTop (hn : 0 < n) : Tendsto (V n) atTop atTop := by
  have hlow : ∀ y : ℝ, 0 ≤ y → y / 2 + (-(1 / n)) ≤ V n y := by
    intro y hy
    have hd : 0 < 1 + n * y / 2 := by positivity
    have h1 : 1 / n * n = 1 := by field_simp
    have h2 : 1 / n * n * y = y := by rw [h1, one_mul]
    have h3 : 0 < 1 / n := by positivity
    unfold V
    rw [le_div_iff₀ hd]
    nlinarith
  have ht : Tendsto (fun y : ℝ => y / 2 + (-(1 / n))) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_div_const (by norm_num))
  exact tendsto_atTop_mono' _ (eventually_ge_atTop 0 |>.mono hlow) ht

end Envelope

/-! ## Proposition 3.5 and Lemma 3.6 in the relay's parameters (KF-CK1 to KF-CK9) -/

section Dimensional

variable {lam Sig Pi G : ℝ}

/-- `√(λ² + 2ΣΠ) > λ` for positive parameters. -/
theorem lam_lt_sqrt (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) :
    lam < Real.sqrt (lam ^ 2 + 2 * Sig * Pi) := by
  rw [Real.lt_sqrt hl.le]
  nlinarith [mul_pos hS hP]

theorem sq_sqrt_disc (hS : 0 < Sig) (hP : 0 < Pi) :
    Real.sqrt (lam ^ 2 + 2 * Sig * Pi) ^ 2 = lam ^ 2 + 2 * Sig * Pi :=
  Real.sq_sqrt (by nlinarith [mul_pos hS hP])

/-- KF-CK1. `σ⋆² > 0`. -/
theorem sigStar_pos (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) : 0 < sigStar lam Sig Pi := by
  have := lam_lt_sqrt hl hS hP
  unfold sigStar
  apply div_pos (by positivity) (by linarith)

/-- KF-CK1. Proposition 3.5: `σ⋆²` solves the steady-state Riccati equation `0 = 2Σ − 2λp − Πp²`. -/
theorem sigStar_riccati (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) :
    2 * Sig - 2 * lam * sigStar lam Sig Pi - Pi * sigStar lam Sig Pi ^ 2 = 0 := by
  have hr := sq_sqrt_disc (lam := lam) hS hP
  have hlt := lam_lt_sqrt hl hS hP
  have hd : lam + Real.sqrt (lam ^ 2 + 2 * Sig * Pi) ≠ 0 := by linarith
  unfold sigStar
  field_simp
  linear_combination (2 * Sig) * hr

/-- KF-CK1 (uniqueness, derived). The only nonnegative root of the Riccati equation is `σ⋆²`. -/
theorem riccati_root_unique (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) {p : ℝ} (hp : 0 ≤ p)
    (h : 2 * Sig - 2 * lam * p - Pi * p ^ 2 = 0) : p = sigStar lam Sig Pi := by
  have h0 := sigStar_riccati hl hS hP
  have hs := sigStar_pos hl hS hP
  have key : (p - sigStar lam Sig Pi) * (Pi * (p + sigStar lam Sig Pi) + 2 * lam) = 0 := by
    linear_combination h0 - h
  rcases mul_eq_zero.1 key with h1 | h1
  · linarith
  · nlinarith

/-- KF-CK2. Proposition 3.5: `G⋆ = pΠ`. -/
theorem gStar_eq (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) :
    gStar lam Sig Pi = sigStar lam Sig Pi * Pi := by
  have hr := sq_sqrt_disc (lam := lam) hS hP
  have hlt := lam_lt_sqrt hl hS hP
  have hd : lam + Real.sqrt (lam ^ 2 + 2 * Sig * Pi) ≠ 0 := by linarith
  unfold gStar sigStar
  field_simp
  linear_combination hr

theorem gStar_pos (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) : 0 < gStar lam Sig Pi := by
  have := lam_lt_sqrt hl hS hP
  unfold gStar
  linarith

/-- `√(1 + ν) = √(λ² + 2ΣΠ)/λ`. -/
theorem sqrt_one_add_nu (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) :
    Real.sqrt (1 + nu lam Sig Pi) = Real.sqrt (lam ^ 2 + 2 * Sig * Pi) / lam := by
  have h : 1 + nu lam Sig Pi = (lam ^ 2 + 2 * Sig * Pi) / lam ^ 2 := by
    rw [nu_eq]
    field_simp
  rw [h, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hl.le]

theorem qStar_nu (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) :
    qStar (nu lam Sig Pi) = 2 * lam / (lam + Real.sqrt (lam ^ 2 + 2 * Sig * Pi)) := by
  have := lam_lt_sqrt hl hS hP
  unfold qStar
  rw [sqrt_one_add_nu hl hS hP]
  field_simp

/-- KF-CK3. Proposition 3.5: `σ⋆²/F = q⋆(ν)`. -/
theorem sigStar_div_floor (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) :
    sigStar lam Sig Pi / floorVar lam Sig = qStar (nu lam Sig Pi) := by
  have := lam_lt_sqrt hl hS hP
  rw [qStar_nu hl hS hP]
  unfold sigStar floorVar
  field_simp

/-- `σ⋆² = F · q⋆(ν)`. -/
theorem sigStar_eq_floor_mul (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) :
    sigStar lam Sig Pi = floorVar lam Sig * qStar (nu lam Sig Pi) := by
  rw [← sigStar_div_floor hl hS hP, mul_div_cancel₀ _ (floorVar_pos hl hS).ne']

/-- KF-CK3. Proposition 3.5: `q⋆ = G⋆/(FΠ)`. -/
theorem q_gStar (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) :
    q lam Sig Pi (gStar lam Sig Pi) = qStar (nu lam Sig Pi) := by
  have hF := floorVar_pos hl hS
  rw [← sigStar_div_floor hl hS hP, gStar_eq hl hS hP]
  unfold q
  field_simp

/-- KF-CK4. Proposition 3.5: the variance formula at `G⋆` is `σ⋆²`. -/
theorem variance_gStar (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) :
    variance lam Sig Pi (gStar lam Sig Pi) = sigStar lam Sig Pi := by
  rw [variance_eq_floor_mul_V hl hS hP (gStar_pos hl hS hP).le, q_gStar hl hS hP,
    V_qStar (nu_pos hl hS hP).le, sigStar_eq_floor_mul hl hS hP]

/-- KF-CK5. Proof of Proposition 3.5: `∂σ²/∂G`, for `λ + G ≠ 0` and `Π ≠ 0`. -/
theorem hasDerivAt_variance_of_ne (hP : Pi ≠ 0) (hG : lam + G ≠ 0) :
    HasDerivAt (fun g => variance lam Sig Pi g) (dVardG lam Sig Pi G) G := by
  have h1 : HasDerivAt (fun g : ℝ => Sig + g ^ 2 / (2 * Pi)) (2 * G / (2 * Pi)) G := by
    have := ((hasDerivAt_pow 2 G).div_const (2 * Pi)).const_add Sig
    convert this using 1
    push_cast
    ring
  have h2 : HasDerivAt (fun g : ℝ => lam + g) 1 G := (hasDerivAt_id G).const_add lam
  refine (h1.div h2 hG).congr_deriv ?_
  unfold dVardG
  field_simp
  ring

/-- KF-CK5. Proof of Proposition 3.5: `∂σ²/∂G` on the registered domain. -/
theorem hasDerivAt_variance (hl : 0 < lam) (hP : 0 < Pi) (hG : 0 ≤ G) :
    HasDerivAt (fun g => variance lam Sig Pi g) (dVardG lam Sig Pi G) G :=
  hasDerivAt_variance_of_ne hP.ne' (variance_den_pos hl hG).ne'

/-- KF-CK6. Proof of Proposition 3.5: the only nonnegative zero of `∂σ²/∂G` is `G⋆`. -/
theorem dVardG_eq_zero_iff (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) (hG : 0 ≤ G) :
    dVardG lam Sig Pi G = 0 ↔ G = gStar lam Sig Pi := by
  have hr := sq_sqrt_disc (lam := lam) hS hP
  have hg := gStar_pos hl hS hP
  have hd : 2 * Pi * (lam + G) ^ 2 ≠ 0 := by positivity
  have key : G ^ 2 + 2 * lam * G - 2 * Sig * Pi =
      (G - gStar lam Sig Pi) * (G + gStar lam Sig Pi + 2 * lam) := by
    unfold gStar
    linear_combination hr
  unfold dVardG
  rw [div_eq_zero_iff, key, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact h
    · linarith
    · exact absurd h hd
  · intro h
    exact Or.inl (Or.inl h)

/-- KF-CK7. Proposition 3.5, over constant gains in the printed formula: `σ⋆² ≤ σ²(G)` for `G ≥ 0`. -/
theorem sigStar_le_variance (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) (hG : 0 ≤ G) :
    sigStar lam Sig Pi ≤ variance lam Sig Pi G := by
  rw [variance_eq_floor_mul_V hl hS hP hG, sigStar_eq_floor_mul hl hS hP, ← V_qStar (nu_pos hl hS hP).le]
  exact mul_le_mul_of_nonneg_left (V_qStar_le (nu_pos hl hS hP) (q_nonneg hl hS hP hG))
    (floorVar_pos hl hS).le

/-- `q` is injective in `G`. -/
theorem q_inj (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) {G' : ℝ} :
    q lam Sig Pi G = q lam Sig Pi G' ↔ G = G' := by
  have hFP : floorVar lam Sig * Pi ≠ 0 := (mul_pos (floorVar_pos hl hS) hP).ne'
  unfold q
  rw [div_left_inj₀ hFP]

/-- KF-CK7. Equality holds exactly at `G⋆`. -/
theorem variance_eq_sigStar_iff (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) (hG : 0 ≤ G) :
    variance lam Sig Pi G = sigStar lam Sig Pi ↔ G = gStar lam Sig Pi := by
  have hF := floorVar_pos hl hS
  rw [variance_eq_floor_mul_V hl hS hP hG, sigStar_eq_floor_mul hl hS hP, mul_right_inj' hF.ne',
    ← V_qStar (nu_pos hl hS hP).le, V_eq_min_iff (nu_pos hl hS hP) (q_nonneg hl hS hP hG),
    ← q_gStar hl hS hP, q_inj hl hS hP]

theorem q_strictMono (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) : StrictMono (q lam Sig Pi) := by
  intro a b h
  have hFP : 0 < floorVar lam Sig * Pi := mul_pos (floorVar_pos hl hS) hP
  unfold q
  exact div_lt_div_of_pos_right h hFP

/-- KF-CK8. Lemma 3.6: `σ²` strictly decreasing in `G` on `[0, G⋆]`. -/
theorem variance_strictAntiOn (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) :
    StrictAntiOn (variance lam Sig Pi) (Icc 0 (gStar lam Sig Pi)) := by
  intro a ha b hb hab
  have hm := q_strictMono hl hS hP
  have hn := nu_pos hl hS hP
  have h0 : q lam Sig Pi 0 = 0 := by simp [q]
  have hqa : q lam Sig Pi a ∈ Icc 0 (qStar (nu lam Sig Pi)) :=
    ⟨h0 ▸ hm.monotone ha.1, q_gStar hl hS hP ▸ hm.monotone ha.2⟩
  have hqb : q lam Sig Pi b ∈ Icc 0 (qStar (nu lam Sig Pi)) :=
    ⟨h0 ▸ hm.monotone hb.1, q_gStar hl hS hP ▸ hm.monotone hb.2⟩
  rw [variance_eq_floor_mul_V hl hS hP ha.1, variance_eq_floor_mul_V hl hS hP hb.1]
  exact mul_lt_mul_of_pos_left (V_strictAntiOn hn hqa hqb (hm hab)) (floorVar_pos hl hS)

/-- KF-CK8. Lemma 3.6: `σ²` strictly increasing in `G` on `[G⋆, ∞)`. -/
theorem variance_strictMonoOn (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) :
    StrictMonoOn (variance lam Sig Pi) (Ici (gStar lam Sig Pi)) := by
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  have hm := q_strictMono hl hS hP
  have hn := nu_pos hl hS hP
  have hg := gStar_pos hl hS hP
  have hqa : q lam Sig Pi a ∈ Ici (qStar (nu lam Sig Pi)) := q_gStar hl hS hP ▸ hm.monotone ha
  have hqb : q lam Sig Pi b ∈ Ici (qStar (nu lam Sig Pi)) := q_gStar hl hS hP ▸ hm.monotone hb
  rw [variance_eq_floor_mul_V hl hS hP (by linarith), variance_eq_floor_mul_V hl hS hP (by linarith)]
  exact mul_lt_mul_of_pos_left (V_strictMonoOn hn hqa hqb (hm hab)) (floorVar_pos hl hS)

/-- KF-CK9. Proposition 3.5: `σ⋆² < F`. -/
theorem sigStar_lt_floor (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) :
    sigStar lam Sig Pi < floorVar lam Sig := by
  rw [sigStar_eq_floor_mul hl hS hP]
  have hF := floorVar_pos hl hS
  have := qStar_lt_one (nu_pos hl hS hP)
  nlinarith

/-- KF-CK7x (derived; added after registration, see REGISTRATION.md). Minimality over every stationary constant
gain, `λ + G > 0`, negative gains included: for `−λ < G < 0` the formula exceeds the floor (001B). -/
theorem sigStar_le_variance_of_den_pos (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) (hd : 0 < lam + G) :
    sigStar lam Sig Pi ≤ variance lam Sig Pi G := by
  rcases le_or_gt 0 G with hG | hG
  · exact sigStar_le_variance hl hS hP hG
  · have h := (RLT.KF001.Controls.floor_lt_variance_iff_of_den_pos hl hS hP hd).2 (Or.inl hG)
    exact ((sigStar_lt_floor hl hS hP).trans h).le

/-- KF-CK9. Proposition 3.5 and section 1.2: `G⋆ < FΠ`. -/
theorem gStar_lt (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) :
    gStar lam Sig Pi < floorVar lam Sig * Pi := by
  rw [gStar_eq hl hS hP]
  exact mul_lt_mul_of_pos_right (sigStar_lt_floor hl hS hP) hP

/-- KF-CK9. Proposition 3.5: `σ⋆²` decreases strictly in `Π > 0`. -/
theorem sigStar_strictAntiOn (hl : 0 < lam) (hS : 0 < Sig) :
    StrictAntiOn (fun P => sigStar lam Sig P) (Ioi 0) := by
  intro a ha b hb hab
  simp only [mem_Ioi] at ha hb
  have h1 : Real.sqrt (lam ^ 2 + 2 * Sig * a) < Real.sqrt (lam ^ 2 + 2 * Sig * b) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have h0 := Real.sqrt_nonneg (lam ^ 2 + 2 * Sig * a)
  unfold sigStar
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)

/-- KF-CK9. Proposition 3.5: `σ⋆² → F` as `Π → 0⁺`. -/
theorem tendsto_sigStar_zero (hl : 0 < lam) (hS : 0 < Sig) :
    Tendsto (fun P => sigStar lam Sig P) (𝓝[>] 0) (𝓝 (floorVar lam Sig)) := by
  have hc : Tendsto (fun P : ℝ => 2 * Sig / (lam + Real.sqrt (lam ^ 2 + 2 * Sig * P))) (𝓝 0)
      (𝓝 (2 * Sig / (lam + Real.sqrt (lam ^ 2 + 2 * Sig * 0)))) := by
    apply Tendsto.div tendsto_const_nhds
    · exact tendsto_const_nhds.add
        ((tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)).sqrt)
    · rw [mul_zero, add_zero, Real.sqrt_sq hl.le]
      linarith
  have h1 : 2 * Sig / (lam + Real.sqrt (lam ^ 2 + 2 * Sig * 0)) = floorVar lam Sig := by
    rw [mul_zero, add_zero, Real.sqrt_sq hl.le, floorVar]
    field_simp
    ring
  rw [h1] at hc
  exact hc.mono_left nhdsWithin_le_nhds

end Dimensional

end RLT.KF001C
