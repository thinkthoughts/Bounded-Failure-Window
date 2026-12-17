/-
RLT-KF-001B: the Normal Form of the white-noise relay over the real numbers.

Source: Holder, "Failure-Set Topology in Stationary Linear Filters", chapter 3,
thesis/Thesis_Draft_full.md at commit 99ff3d16c88d8a65b24cc32129a87c2230d97be3.
The row identifiers (KF-...) are those of rlt-kf-001/CORRESPONDENCE.md.

Boundary. `variance` is introduced here as a formula. The statement that this formula is the
stationary variance of the stochastic relay (Proposition 3.1) is a premise of the source and is
outside this file: nothing below mentions a random process. Every theorem is exact real algebra.
-/
import Mathlib.Tactic

namespace RLT.KF001

/-! ## Definitions (KF-D1 to KF-D5) -/

/-- KF-D1. The floor `F = Σ/λ`. -/
noncomputable def floorVar (lam Sig : ℝ) : ℝ := Sig / lam

/-- KF-D2. The variance expression of Proposition 3.1, `(Σ + G²/(2Π)) / (λ + G)`. -/
noncomputable def variance (lam Sig Pi G : ℝ) : ℝ := (Sig + G ^ 2 / (2 * Pi)) / (lam + G)

/-- KF-D3. The coordinate `ν = 2FΠ/λ`. -/
noncomputable def nu (lam Sig Pi : ℝ) : ℝ := 2 * floorVar lam Sig * Pi / lam

/-- KF-D4. The coordinate `q = G/(FΠ)`. -/
noncomputable def q (lam Sig Pi G : ℝ) : ℝ := G / (floorVar lam Sig * Pi)

/-- KF-D5. The surface `𝒱(ν, q) = (1 + νq²/4) / (1 + νq/2)`. -/
noncomputable def V (n x : ℝ) : ℝ := (1 + n * x ^ 2 / 4) / (1 + n * x / 2)

/-! ## Positivity (KF-P1 to KF-P6) -/

section Positivity

variable {lam Sig Pi G n x : ℝ}

/-- KF-P1. The floor is positive. -/
theorem floorVar_pos (hl : 0 < lam) (hS : 0 < Sig) : 0 < floorVar lam Sig :=
  div_pos hS hl

/-- KF-P2. `ν` is positive. -/
theorem nu_pos (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) : 0 < nu lam Sig Pi := by
  have hF := floorVar_pos hl hS
  unfold nu
  positivity

/-- KF-P3. `q` is nonnegative. -/
theorem q_nonneg (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) (hG : 0 ≤ G) :
    0 ≤ q lam Sig Pi G := by
  have hF := floorVar_pos hl hS
  unfold q
  positivity

/-- KF-P4. The denominator of the variance expression is positive. -/
theorem variance_den_pos (hl : 0 < lam) (hG : 0 ≤ G) : 0 < lam + G := by
  positivity

/-- KF-P5. The denominator of the surface is positive. -/
theorem V_den_pos (hn : 0 < n) (hx : 0 ≤ x) : 0 < 1 + n * x / 2 := by
  positivity

/-- KF-P6. The denominator of the excess identity is positive. -/
theorem excess_den_pos (hn : 0 < n) (hx : 0 ≤ x) : 0 < 4 + 2 * n * x := by
  positivity

end Positivity

/-! ## Coordinates and the normal form (KF-C1 to KF-C4, KF-T1) -/

section NormalForm

variable {lam Sig Pi G : ℝ}

/-- KF-C1. The second printed form of `ν`: `2FΠ/λ = 2ΣΠ/λ²`. -/
theorem nu_eq (lam Sig Pi : ℝ) : nu lam Sig Pi = 2 * Sig * Pi / lam ^ 2 := by
  unfold nu floorVar
  ring

/-- KF-C2. The substitution `G = qFΠ` used in the source's proof. -/
theorem gain_eq (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) :
    G = q lam Sig Pi G * floorVar lam Sig * Pi := by
  unfold q floorVar
  field_simp

/-- KF-C3. The source's step `G/λ = νq/2`. -/
theorem gain_div_lam (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) :
    G / lam = nu lam Sig Pi * q lam Sig Pi G / 2 := by
  unfold nu q floorVar
  field_simp

/-- KF-C4. The source's step `G²/(2ΠΣ) = νq²/4`. -/
theorem gain_sq_div (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) :
    G ^ 2 / (2 * Pi * Sig) = nu lam Sig Pi * q lam Sig Pi G ^ 2 / 4 := by
  unfold nu q floorVar
  field_simp
  ring

/-- KF-T1. Theorem 3.2 (normal form): `σ²/F = 𝒱(ν, q)`. -/
theorem normal_form (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) (hG : 0 ≤ G) :
    variance lam Sig Pi G / floorVar lam Sig = V (nu lam Sig Pi) (q lam Sig Pi G) := by
  have hden : lam + G ≠ 0 := (variance_den_pos hl hG).ne'
  unfold V
  rw [← gain_div_lam hl hS hP, ← gain_sq_div hl hS hP]
  unfold variance floorVar
  have h1 : 1 + G / lam ≠ 0 := by positivity
  field_simp

/-- KF-T1'. The product form used in section 3.7: `σ² = F · 𝒱(ν, q)`. -/
theorem variance_eq_floor_mul_V (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) (hG : 0 ≤ G) :
    variance lam Sig Pi G = floorVar lam Sig * V (nu lam Sig Pi) (q lam Sig Pi G) := by
  rw [← normal_form hl hS hP hG, mul_div_cancel₀ _ (floorVar_pos hl hS).ne']

/-- KF-C5. Every `ν > 0`, `q ≥ 0` comes from admissible parameters, so statements about `𝒱` on
that quadrant are statements about the relay's variance expression, and none is vacuous. -/
theorem exists_parameters {n x : ℝ} (hn : 0 < n) (hx : 0 ≤ x) :
    ∃ lam Sig Pi G : ℝ, 0 < lam ∧ 0 < Sig ∧ 0 < Pi ∧ 0 ≤ G ∧
      nu lam Sig Pi = n ∧ q lam Sig Pi G = x := by
  refine ⟨1, 1, n / 2, x * (n / 2), one_pos, one_pos, by positivity, by positivity, ?_, ?_⟩
  · unfold nu floorVar; ring
  · unfold q floorVar; field_simp

end NormalForm

/-! ## The excess identity and the floor crossing on the surface (KF-T2, KF-T3, KF-B1 to KF-B4) -/

section Surface

variable {n x : ℝ}

/-- KF-T2. The excess identity: `𝒱(ν, q) − 1 = νq(q − 2)/(4 + 2νq)`. -/
theorem excess_identity (hn : 0 < n) (hx : 0 ≤ x) :
    V n x - 1 = n * x * (x - 2) / (4 + 2 * n * x) := by
  have h1 := (V_den_pos hn hx).ne'
  have h2 := (excess_den_pos hn hx).ne'
  unfold V
  rw [div_sub_one h1, div_eq_div_iff h1 h2]
  ring

/-- KF-T3. The floor crossing: `𝒱(ν, q) > 1` if and only if `q > 2`. -/
theorem one_lt_V_iff (hn : 0 < n) (hx : 0 ≤ x) : 1 < V n x ↔ 2 < x := by
  have hd := excess_den_pos hn hx
  rw [← sub_pos, excess_identity hn hx, div_pos_iff_of_pos_right hd]
  constructor
  · intro h
    by_contra hle
    have : n * x * (x - 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [not_lt.mp hle])
    linarith
  · intro h
    have hx' : 0 < x := by linarith
    exact mul_pos (mul_pos hn hx') (by linarith)

/-- KF-B1. Boundary `q = 0`: the surface is exactly at the floor. -/
@[simp] theorem V_zero (n : ℝ) : V n 0 = 1 := by
  simp [V]

/-- KF-B2. Boundary `q = 2`: the surface is exactly at the floor. -/
theorem V_two (hn : 0 < n) : V n 2 = 1 := by
  have h := excess_identity hn (x := 2) (by norm_num)
  have h0 : V n 2 - 1 = 0 := by rw [h]; ring
  linarith

/-- KF-B3. The floor is attained at `q = 0` and `q = 2` and nowhere else. -/
theorem V_eq_one_iff (hn : 0 < n) (hx : 0 ≤ x) : V n x = 1 ↔ x = 0 ∨ x = 2 := by
  have hd := (excess_den_pos hn hx).ne'
  rw [← sub_eq_zero, excess_identity hn hx, div_eq_zero_iff]
  simp [hd, hn.ne', sub_eq_zero]

/-- KF-B4. Strictly between the two boundary points the surface is below the floor. -/
theorem V_lt_one_iff (hn : 0 < n) (hx : 0 ≤ x) : V n x < 1 ↔ 0 < x ∧ x < 2 := by
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne hx ?_, ?_⟩
    · rintro rfl
      simp at h
    · by_contra hge
      rcases (not_lt.mp hge).eq_or_lt with h2 | h2
      · exact absurd ((V_eq_one_iff hn hx).2 (Or.inr h2.symm)) h.ne
      · exact absurd ((one_lt_V_iff hn hx).2 h2) (not_lt.mpr h.le)
  · rintro ⟨h0, h2⟩
    rcases lt_trichotomy (V n x) 1 with h | h | h
    · exact h
    · rcases (V_eq_one_iff hn hx).1 h with h | h <;> linarith
    · exact absurd ((one_lt_V_iff hn hx).1 h) (by linarith)

end Surface

/-! ## Corollary 3.3 in the relay's own parameters (KF-T4, KF-T5, KF-B5 to KF-B7) -/

section Dimensional

variable {lam Sig Pi G : ℝ}

/-- KF-T4. Corollary 3.3: `σ² > F` if and only if `q > 2`. -/
theorem floor_lt_variance_iff_q (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) (hG : 0 ≤ G) :
    floorVar lam Sig < variance lam Sig Pi G ↔ 2 < q lam Sig Pi G := by
  rw [← one_lt_V_iff (nu_pos hl hS hP) (q_nonneg hl hS hP hG), ← normal_form hl hS hP hG,
    one_lt_div (floorVar_pos hl hS)]

/-- KF-C6. `q > 2` is the dimensional condition `G > 2FΠ`. -/
theorem two_lt_q_iff (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) :
    2 < q lam Sig Pi G ↔ 2 * floorVar lam Sig * Pi < G := by
  have hFP : 0 < floorVar lam Sig * Pi := mul_pos (floorVar_pos hl hS) hP
  unfold q
  rw [lt_div_iff₀ hFP, mul_assoc]

/-- KF-T5. Corollary 3.3 in dimensional form: `σ² > F` if and only if `G > 2FΠ`. -/
theorem floor_lt_variance_iff_gain (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) (hG : 0 ≤ G) :
    floorVar lam Sig < variance lam Sig Pi G ↔ 2 * floorVar lam Sig * Pi < G :=
  (floor_lt_variance_iff_q hl hS hP hG).trans (two_lt_q_iff hl hS hP)

/-- KF-B5. Boundary `q = 0` in the relay's parameters: zero gain leaves the floor. -/
theorem variance_zero_gain (lam Sig Pi : ℝ) : variance lam Sig Pi 0 = floorVar lam Sig := by
  simp [variance, floorVar]

/-- KF-B6. Boundary `q = 2` in the relay's parameters: the gain `2FΠ` returns to the floor. -/
theorem variance_crossing_gain (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) :
    variance lam Sig Pi (2 * floorVar lam Sig * Pi) = floorVar lam Sig := by
  have hF := floorVar_pos hl hS
  have hq : q lam Sig Pi (2 * floorVar lam Sig * Pi) = 2 := by
    unfold q
    field_simp
  rw [variance_eq_floor_mul_V hl hS hP (by positivity), hq, V_two (nu_pos hl hS hP), mul_one]

/-- KF-B7. The variance equals the floor exactly at the gains `0` and `2FΠ`. -/
theorem variance_eq_floor_iff (hl : 0 < lam) (hS : 0 < Sig) (hP : 0 < Pi) (hG : 0 ≤ G) :
    variance lam Sig Pi G = floorVar lam Sig ↔ G = 0 ∨ G = 2 * floorVar lam Sig * Pi := by
  have hF := floorVar_pos hl hS
  have hFP : floorVar lam Sig * Pi ≠ 0 := (mul_pos hF hP).ne'
  rw [← div_eq_one_iff_eq hF.ne', normal_form hl hS hP hG,
    V_eq_one_iff (nu_pos hl hS hP) (q_nonneg hl hS hP hG)]
  unfold q
  rw [div_eq_zero_iff, div_eq_iff hFP, mul_assoc]
  simp [hFP]

end Dimensional

end RLT.KF001
