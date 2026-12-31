/-
RLT-KF-006: Corollary 7.3 of J. Holder, "Shape Classification of Failure-Sets in Stationary Linear Filters" (v1.1).
Definitions: failure sets and their classes on a domain with or without its ends; the causal order of Definition 7.1 for joint laws,
with no Gaussian law, no linearity and no spectrum; the error at a time; cyclostationarity; H2′. Row identifiers: REGISTRATION.md.
-/
import RltKf004.Bridge

namespace RLT.KF006

open MeasureTheory ProbabilityTheory Set Filter Topology

/-- The failure set `{θ ∈ D : P(θ) > R}`, `R` the tolerance `R²`. -/
def failureSet {ι : Type*} (D : Set ι) (P : ι → ℝ) (R : ℝ) : Set ι :=
  {θ | θ ∈ D ∧ R < P θ}

/-- `ℓ = 1`: the failure set contains all of the domain up to one of its points. -/
def LowerRay {ι : Type*} [hι : Preorder ι] (D F : Set ι) : Prop :=
  ∃ c ∈ F, ∀ θ ∈ D, θ ≤ c → θ ∈ F

/-- `h = 1`: the failure set contains all of the domain from one of its points on. -/
def UpperRay {ι : Type*} [hι : Preorder ι] (D F : Set ι) : Prop :=
  ∃ c ∈ F, ∀ θ ∈ D, c ≤ θ → θ ∈ F

/-- `k ≥ 1`: some point of the failure set has points of the domain outside it on both sides. -/
def HasWindow {ι : Type*} [hι : Preorder ι] (D F : Set ι) : Prop :=
  ∃ θ ∈ F, (∃ u ∈ D, u ∉ F ∧ u < θ) ∧ ∃ v ∈ D, v ∉ F ∧ θ < v

/-- Empty, All, or a lower ray without upper ray; and no window component. -/
def LowerClass {ι : Type*} [hι : Preorder ι] (D F : Set ι) : Prop :=
  (F = ∅ ∨ F = D ∨ (LowerRay D F ∧ ¬ UpperRay D F)) ∧ ¬ HasWindow D F

/-- Empty, All, or an upper ray without lower ray; and no window component. -/
def UpperClass {ι : Type*} [hι : Preorder ι] (D F : Set ι) : Prop :=
  (F = ∅ ∨ F = D ∨ (UpperRay D F ∧ ¬ LowerRay D F)) ∧ ¬ HasWindow D F

/-- A set of one of the listed forms on the domain `D`: empty, all, or one of the segments `seg x`, `x ∈ X`. -/
def Forms (D X : Set ℝ) (seg : ℝ → Set ℝ) (F : Set ℝ) : Prop :=
  F = ∅ ∨ F = D ∨ ∃ x ∈ X, F = seg x

/-- The condition H2′ of the thesis (C2′ in the repository draft), its part on pieces: finitely many points cut the domain into pieces
on which the curve is strictly monotone or constant. -/
def FinitelyManyPieces (D : Set ℝ) (P : ℝ → ℝ) : Prop :=
  ∃ E : Finset ℝ, ∀ u v, u < v → Ioo u v ⊆ D → (∀ e ∈ E, e ∉ Ioo u v) →
    StrictMonoOn P (Ioo u v) ∨ StrictAntiOn P (Ioo u v) ∨ ∀ x ∈ Ioo u v, ∀ y ∈ Ioo u v, P x = P y

/-- Definition 7.1 for joint laws of (signal, observation): some space carries `(s, Y₂)` with the law `L₂`, a `U` independent of the pair,
and a causal garbling `Y'` such that `(s, Y')` has the joint law `L₁`. The garbling is arbitrary, linear or not. -/
def CausalLE {S J O₁ O₂ : Type} [iS : MeasurableSpace S] [iJ : Preorder J] [i₁ : MeasurableSpace O₁] [i₂ : MeasurableSpace O₂]
    (L₁ : Measure (S × (J → O₁))) (L₂ : Measure (S × (J → O₂))) : Prop :=
  ∃ (Ω V : Type) (_mΩ : MeasurableSpace Ω) (_mV : MeasurableSpace V) (P : Measure Ω) (s : Ω → S) (Y₂ : J → Ω → O₂) (Y' : J → Ω → O₁) (U : Ω → V),
    IsProbabilityMeasure P ∧ KF003.CausalGarbling P s Y₂ U Y' ∧ P.map (fun ω => (s ω, KF003.path Y₂ ω)) = L₂ ∧
      P.map (fun ω => (s ω, KF003.path Y' ω)) = L₁

/-- The optimal error for the target `z(s)` given the observations with index in `A`, as a function of the joint law. -/
noncomputable def err {S J O : Type} [iS : MeasurableSpace S] [iO : MeasurableSpace O] (L : Measure (S × (J → O))) (A : Set J) (z : S → ℝ) : ℝ :=
  KF003.mse L (KF003.obsField (fun u (p : S × (J → O)) => p.2 u) A) (fun p => z p.1)

/-- `P(θ, t)`: the error of the signal at time `t` given the observations `A t` available at `t`. -/
noncomputable def phaseErr {J O : Type} [iO : MeasurableSpace O] (L : Measure ((ℝ → ℝ) × (J → O))) (A : ℝ → Set J) (t : ℝ) : ℝ :=
  err L (A t) fun x => x t

/-- Cyclostationarity with period `T`: the joint law is unchanged when time moves by `T`; `σ` is the shift of the observation index. -/
def Cyclostationary {J O : Type} [iO : MeasurableSpace O] (L : Measure ((ℝ → ℝ) × (J → O))) (A : ℝ → Set J) (T : ℝ) : Prop :=
  ∃ σ : J → J, (∀ t, σ '' A t = A (t + T)) ∧ L.map (fun p => (fun u => p.1 (u + T), fun j => p.2 (σ j))) = L

/-- The time average of an error curve over `[0, T]`. -/
noncomputable def average (T : ℝ) (Q : ℝ → ℝ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, Q t

end RLT.KF006
