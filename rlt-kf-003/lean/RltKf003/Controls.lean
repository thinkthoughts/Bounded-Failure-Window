/-
RLT-KF-003 controls: refutations of altered statements, and one strict instance, on the space of two fair bits.
Identifiers: REGISTRATION.md section 8. "Error 0 against 1/4" means that the altered inequality would read 0 ≥ 1/4.
-/
import RltKf003.Garbling

namespace RLT.KF003.Controls

open MeasureTheory ProbabilityTheory Set

/-- Two fair, independent bits. -/
noncomputable def fair : Measure (Bool × Bool) :=
  (4⁻¹ : ENNReal) • (Measure.dirac (false, false) + Measure.dirac (false, true) + Measure.dirac (true, false)
    + Measure.dirac (true, true))

/-- A bit as a real number. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- The first bit, the second bit, their sum modulo 2, and a constant. -/
abbrev fstB : Bool × Bool → Bool := Prod.fst
abbrev sndB : Bool × Bool → Bool := Prod.snd
abbrev xorB : Bool × Bool → Bool := fun ω => xor ω.1 ω.2
abbrev nil : Bool × Bool → Bool := fun _ => false

theorem fair_apply (S : Set (Bool × Bool)) : fair S = 4⁻¹ * (S.indicator 1 (false, false) + S.indicator 1 (false, true)
    + S.indicator 1 (true, false) + S.indicator 1 (true, true)) := by
  simp [fair]
  ring

instance : IsProbabilityMeasure fair := ⟨by
  rw [fair_apply]
  simp only [indicator_univ, Pi.one_apply]
  rw [show (1 + 1 + 1 + 1 : ENNReal) = 4 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

theorem integral_fair (g : Bool × Bool → ℝ) :
    ∫ ω, g ω ∂fair = (g (false, false) + g (false, true) + g (true, false) + g (true, true)) / 4 := by
  have i : ∀ (ν : Measure (Bool × Bool)) [IsFiniteMeasure ν], Integrable g ν := fun ν _ => .of_finite
  rw [fair, integral_smul_measure, integral_add_measure (i _) (i _), integral_add_measure (i _) (i _),
    integral_add_measure (i _) (i _)]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

theorem memLp (g : Bool × Bool → ℝ) : MemLp g 2 fair := .of_discrete

theorem meas {X : Type*} [MeasurableSpace X] (g : Bool × Bool → X) : Measurable g := .of_discrete

/-- Independence of two bit-valued functions of the two fair bits, decided by the four elementary products. -/
theorem indep_of_table (X Y : Bool × Bool → Bool)
    (h : ∀ x y, fair (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = fair (X ⁻¹' {x}) * fair (Y ⁻¹' {y})) : IndepFun X Y fair := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (meas X).aemeasurable (meas Y).aemeasurable]
  refine Measure.ext_of_singleton fun p => ?_
  obtain ⟨x, y⟩ := p
  rw [← singleton_prod_singleton, Measure.prod_prod, Measure.map_apply (meas _) (.of_discrete),
    Measure.map_apply (meas _) (.of_discrete), Measure.map_apply (meas _) (.of_discrete), ← h x y]
  rfl

theorem quarter : (4⁻¹ : ENNReal) = 4⁻¹ * (1 + 1) * (4⁻¹ * (1 + 1)) := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp [ENNReal.mul_eq_top])]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_add_one_eq_two]
  norm_num

theorem indep_fst_snd : IndepFun fstB sndB fair :=
  indep_of_table _ _ fun x y => by cases x <;> cases y <;> simpa [fair_apply, indicator] using quarter

theorem indep_xor_fst : IndepFun xorB fstB fair :=
  indep_of_table _ _ fun x y => by cases x <;> cases y <;> simpa [fair_apply, indicator] using quarter

theorem indep_xor_snd : IndepFun xorB sndB fair :=
  indep_of_table _ _ fun x y => by cases x <;> cases y <;> simpa [fair_apply, indicator] using quarter

/-- A target that the σ-field determines has error 0. -/
theorem mse_determined {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ m0)
    {Z : Ω → ℝ} (hZ : Measurable[m] Z) (hi : Integrable Z μ) : mse μ m Z = 0 := by
  rw [mse, condExp_of_stronglyMeasurable hm hZ.stronglyMeasurable hi]
  simp

theorem le_all (m : MeasurableSpace (Bool × Bool)) : m ≤ Prod.instMeasurableSpace :=
  fun S _ => @MeasurableSet.of_discrete _ Prod.instMeasurableSpace _ S

theorem mse_known (m : MeasurableSpace (Bool × Bool)) {Z : Bool × Bool → ℝ} (hZ : Measurable[m] Z) : mse fair m Z = 0 :=
  mse_determined (le_all m) hZ ((memLp Z).integrable (by norm_num))

/-- A fair bit independent of the observation has error 1/4. -/
theorem mse_unknown {O : Type*} [MeasurableSpace O] {X : Bool × Bool → Bool} {Y : Bool × Bool → O}
    (hi : IndepFun X Y fair) (hX : ∫ ω, bit (X ω) ∂fair = 1 / 2) : mse fair (sig Y) (bit ∘ X) = 1 / 4 := by
  have e : fair[bit ∘ X|sig Y] =ᵐ[fair] fun _ => ∫ ω, (bit ∘ X) ω ∂fair :=
    condExp_indep_eq (meas X).comap_le (meas Y).comap_le
      ((Measurable.of_discrete (f := bit)).comp (comap_measurable X)).stronglyMeasurable hi
  have h1 : mse fair (sig Y) (bit ∘ X) = ∫ ω, (bit (X ω) - 1 / 2) ^ 2 ∂fair :=
    integral_congr_ae (e.mono fun ω hω => by simp only [hω, Function.comp_apply, hX])
  have h2 : ∀ b, (bit b - 1 / 2) ^ 2 = 1 / 4 := fun b => by cases b <;> norm_num [bit]
  simp only [h1, h2, integral_const, probReal_univ, one_smul]

theorem known (X : Bool × Bool → Bool) : Measurable[sig X] (bit ∘ X) :=
  (Measurable.of_discrete (f := bit)).comp (comap_measurable X)

theorem half_fst : ∫ ω, bit (fstB ω) ∂fair = 1 / 2 := by rw [integral_fair]; norm_num [bit]
theorem half_snd : ∫ ω, bit (sndB ω) ∂fair = 1 / 2 := by rw [integral_fair]; norm_num [bit]
theorem half_xor : ∫ ω, bit (xorB ω) ∂fair = 1 / 2 := by rw [integral_fair]; norm_num [bit]

theorem indep_nil (X : Bool × Bool → Bool) : IndepFun X nil fair := indepFun_const_right _ _

theorem sig_comp_le {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X'] (g : X → X') (hg : Measurable g)
    (a : Bool × Bool → X) : sig (fun ω => g (a ω)) ≤ sig a :=
  (hg.comp (comap_measurable a)).comap_le

theorem not_ge : ¬ (0 : ℝ) ≥ 1 / 4 := by norm_num

/-- NC-G01. Separate independence of `U` from `s` and from `Y₂` is not enough. -/
theorem ncG01_pairwise_independence : ¬ ∀ s Y₂ U Y' : Bool × Bool → Bool, IndepFun U s fair → IndepFun U Y₂ fair →
    sig Y' ≤ sig Y₂ ⊔ sig U → mse fair (sig Y') (bit ∘ s) ≥ mse fair (sig Y₂) (bit ∘ s) := fun h => by
  have hle : sig xorB ≤ sig fstB ⊔ sig sndB := by
    rw [← sig_prodMk]
    exact sig_comp_le (fun p : Bool × Bool => xor p.1 p.2) .of_discrete _
  have := h xorB fstB sndB xorB indep_xor_snd.symm indep_fst_snd.symm hle
  rw [mse_known _ (known xorB), mse_unknown indep_xor_fst half_xor] at this
  exact not_ge this

/-- NC-G02. Under the same weakening, `𝔼[Z | Y₂, U] = 𝔼[Z | Y₂]` fails. -/
theorem ncG02_pairwise_condExp : ¬ ∀ s Y₂ U : Bool × Bool → Bool, IndepFun U s fair → IndepFun U Y₂ fair →
    fair[bit ∘ s|sig Y₂ ⊔ sig U] =ᵐ[fair] fair[bit ∘ s|sig Y₂] := fun h => by
  have e := h xorB fstB sndB indep_xor_snd.symm indep_fst_snd.symm
  have hle : sig xorB ≤ sig fstB ⊔ sig sndB := by
    rw [← sig_prodMk]
    exact sig_comp_le (fun p : Bool × Bool => xor p.1 p.2) .of_discrete _
  have h1 : mse fair (sig fstB ⊔ sig sndB) (bit ∘ xorB) = mse fair (sig fstB) (bit ∘ xorB) :=
    integral_congr_ae (e.mono fun ω hω => by simp only [hω])
  rw [mse_known _ ((known xorB).mono hle le_rfl), mse_unknown indep_xor_fst half_xor] at h1
  norm_num at h1

/-- NC-G03. The garbled observation must be measurable with respect to `σ(Y₂) ∨ σ(U)`. -/
theorem ncG03_measurability : ¬ ∀ s Y₂ U Y' : Bool × Bool → Bool, IndepFun U (fun ω => (s ω, Y₂ ω)) fair →
    mse fair (sig Y') (bit ∘ s) ≥ mse fair (sig Y₂) (bit ∘ s) := fun h => by
  have := h fstB nil nil fstB (indepFun_const_left _ _)
  rw [mse_known _ (known fstB), mse_unknown (indep_nil _) half_fst] at this
  exact not_ge this

/-- NC-G04. Equal marginal laws in place of the joint law. -/
theorem ncG04_marginal_laws : ¬ ∀ s Y₂ U Y' s₁ Y₁ : Bool × Bool → Bool, Garbling fair s Y₂ U Y' →
    fair.map s = fair.map s₁ → fair.map Y' = fair.map Y₁ →
    mse fair (sig Y₁) (bit ∘ s₁) ≥ mse fair (sig Y₂) (bit ∘ s) := fun h => by
  have g : Garbling fair fstB sndB nil sndB :=
    ⟨meas _, meas _, meas _, meas _, indepFun_const_left _ _, le_sup_left⟩
  have hm : fair.map sndB = fair.map fstB := Measure.ext_of_singleton fun b => by
    rw [Measure.map_apply (meas _) .of_discrete, Measure.map_apply (meas _) .of_discrete]
    cases b <;> simp [fair_apply, indicator]
  have := h fstB sndB nil sndB fstB fstB g rfl hm
  rw [mse_known _ (known fstB), mse_unknown indep_fst_snd half_fst] at this
  exact not_ge this

/-- NC-G05. Joint laws of `(s, Y(t))` at each single `t`, in place of the joint law with the path. -/
theorem ncG05_single_time_laws : ¬ ∀ (s U : Bool × Bool → Bool) (Y₂ Y' Y₁ : Bool → Bool × Bool → Bool),
    Garbling fair s (path Y₂) U (path Y') →
    (∀ t, fair.map (fun ω => (s ω, Y' t ω)) = fair.map (fun ω => (s ω, Y₁ t ω))) →
    mse fair (sig (path Y₁)) (bit ∘ s) ≥ mse fair (sig (path Y₂)) (bit ∘ s) := fun h => by
  let Y₂ : Bool → Bool × Bool → Bool := fun _ => sndB
  let Y₁ : Bool → Bool × Bool → Bool := fun t => if t then xorB else sndB
  have g : Garbling fair fstB (path Y₂) nil (path Y₂) :=
    ⟨meas _, meas _, meas _, meas _, indepFun_const_left _ _, le_sup_left⟩
  have hl : ∀ t, fair.map (fun ω => (fstB ω, Y₂ t ω)) = fair.map (fun ω => (fstB ω, Y₁ t ω)) := fun t => by
    cases t
    · rfl
    · refine Measure.ext_of_singleton fun p => ?_
      rw [Measure.map_apply (meas _) .of_discrete, Measure.map_apply (meas _) .of_discrete]
      obtain ⟨a, b⟩ := p
      cases a <;> cases b <;> simp [fair_apply, indicator, Y₂, Y₁]
  have h1 : Measurable[sig (path Y₁)] (bit ∘ fstB) := by
    have e : bit ∘ fstB = (fun y : Bool → Bool => bit (xor (y true) (y false))) ∘ path Y₁ := by
      funext ω
      obtain ⟨a, b⟩ := ω
      cases a <;> cases b <;> rfl
    rw [e]
    exact (Measurable.of_discrete).comp (comap_measurable _)
  have h2 : IndepFun fstB (path Y₂) fair :=
    indep_fst_snd.comp (φ := id) (ψ := fun b (_ : Bool) => b) measurable_id .of_discrete
  have := h fstB nil Y₂ Y₂ Y₁ g hl
  rw [mse_known _ h1, mse_unknown h2 half_fst] at this
  exact not_ge this

/-- NC-G06. The inequality does not hold in the other direction. -/
theorem ncG06_direction : ¬ ∀ s Y₂ U Y' : Bool × Bool → Bool, Garbling fair s Y₂ U Y' →
    mse fair (sig Y') (bit ∘ s) ≤ mse fair (sig Y₂) (bit ∘ s) := fun h => by
  have := h fstB fstB nil nil
    ⟨meas _, meas _, meas _, meas _, indepFun_const_left _ _, le_sup_right⟩
  rw [mse_known _ (known fstB), mse_unknown (indep_nil _) half_fst] at this
  norm_num at this

/-- NC-G07. The inequality is not strict in general. -/
theorem ncG07_strict : ¬ ∀ s Y₂ U Y' : Bool × Bool → Bool, Garbling fair s Y₂ U Y' →
    mse fair (sig Y') (bit ∘ s) > mse fair (sig Y₂) (bit ∘ s) := fun h =>
  lt_irrefl _ (h fstB sndB nil sndB ⟨meas _, meas _, meas _, meas _, indepFun_const_left _ _, le_sup_left⟩)

/-- NC-G08. The target must be measurable with respect to the signal. -/
theorem ncG08_target : ¬ ∀ (s Y₂ U Y' : Bool × Bool → Bool) (Z : Bool × Bool → ℝ), Garbling fair s Y₂ U Y' →
    mse fair (sig Y') Z ≥ mse fair (sig Y₂) Z := fun h => by
  have := h fstB nil sndB sndB (bit ∘ sndB)
    ⟨meas _, meas _, meas _, meas _, indep_fst_snd.symm.comp (φ := id) (ψ := fun b => (b, false)) measurable_id .of_discrete,
      le_sup_right⟩
  rw [mse_known _ (known sndB), mse_unknown (indep_nil _) half_snd] at this
  exact not_ge this

/-- NC-G09. A garbling of whole paths does not order the errors at each time. Times are `false ≤ true`. -/
theorem ncG09_causality : ¬ ∀ (s U : Bool × Bool → Bool) (Y₂ Y' : Bool → Bool × Bool → Bool),
    Garbling fair s (path Y₂) U (path Y') →
    ∀ t, mse fair (obsField Y' (Iic t)) (bit ∘ s) ≥ mse fair (obsField Y₂ (Iic t)) (bit ∘ s) := fun h => by
  let Y₂ : Bool → Bool × Bool → Bool := fun t => if t then fstB else nil
  let Y' : Bool → Bool × Bool → Bool := fun t => if t then nil else fstB
  have hle : sig (path Y') ≤ sig (path Y₂) := by
    have e : path Y' = fun ω => (fun (y : Bool → Bool) t => y (!t)) (path Y₂ ω) := by
      funext ω t
      cases t <;> rfl
    rw [e]
    exact sig_comp_le (fun (y : Bool → Bool) t => y (!t)) .of_discrete _
  have g : Garbling fair fstB (path Y₂) nil (path Y') :=
    ⟨meas _, meas _, meas _, meas _, indepFun_const_left _ _, hle.trans le_sup_left⟩
  have hI : Iic false = {false} := by ext t; cases t <;> simp
  have f1 : obsField Y' (Iic false) = sig fstB := by simp [obsField, hI, Y']
  have f2 : obsField Y₂ (Iic false) = sig nil := by simp [obsField, hI, Y₂]
  have := h fstB nil Y₂ Y' g false
  rw [f1, f2, mse_known _ (known fstB), mse_unknown (indep_nil _) half_fst] at this
  exact not_ge this

/-- NC-G10. The projection property fails for estimators that the σ-field does not determine. -/
theorem ncG10_estimator : ¬ ∀ (Y : Bool × Bool → Bool) (Z W : Bool × Bool → ℝ),
    mse fair (sig Y) Z ≤ ∫ ω, (Z ω - W ω) ^ 2 ∂fair := fun h => by
  have := h nil (bit ∘ fstB) (bit ∘ fstB)
  rw [mse_unknown (indep_nil _) half_fst] at this
  norm_num at this

/-- PC-G1. The printed hypotheses are satisfiable, with a strict inequality: 1/4 > 0. -/
theorem pcG1_strict_garbling : ∃ s Y₂ U Y' : Bool × Bool → Bool, Garbling fair s Y₂ U Y' ∧
    mse fair (sig Y') (bit ∘ s) = 1 / 4 ∧ mse fair (sig Y₂) (bit ∘ s) = 0 :=
  ⟨fstB, fstB, sndB, sndB,
    ⟨meas _, meas _, meas _, meas _, indep_fst_snd.symm.comp (φ := id) (ψ := fun b => (b, b)) measurable_id .of_discrete,
      le_sup_right⟩,
    mse_unknown indep_fst_snd half_fst, mse_known _ (known fstB)⟩

end RLT.KF003.Controls
