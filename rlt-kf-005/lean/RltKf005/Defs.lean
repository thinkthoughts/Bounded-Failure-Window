/-
RLT-KF-005, definitions: every new definition that occurs in a registered statement, in the order of ChallengeI.lean.
The signal and noise model, spectral measures and symbols are the accepted 004 definitions, imported. REGISTRATION.md, section 3.
-/
import RltKf004.Bridge
import RltKf004.Levy

namespace RLT.KF005

open MeasureTheory ProbabilityTheory Set Filter Topology RLT.KF004

/-- The Fourier transform `∫_I e^{iuω} du` of the signed indicator of an interval. -/
noncomputable def spanFT (I : Span) (ω : ℝ) : ℂ :=
  ⟨spanCos I ω, spanSin I ω⟩

/-- The interval moved back by `u`. -/
noncomputable def shift (I : Span) (u : ℝ) : Span :=
  ⟨I.left - u, I.right - u⟩

/-- A transfer function of a real filter: measurable, with `H(-ω) = conj H(ω)`. -/
structure Transfer (H : ℝ → ℂ) : Prop where
  meas : Measurable H
  herm : ∀ ω, H (-ω) = (starRingEnd ℂ) (H ω)

/-- The real symbol of the filtered interval, `Re + Im` of `H(ω) ∫_I e^{iuω} du`. For `H = 1` it is `spanCas`. -/
noncomputable def filtSym (H : ℝ → ℂ) (I : Span) (ω : ℝ) : ℝ :=
  (H ω * spanFT I ω).re + (H ω * spanFT I ω).im

/-- Class T. `Z` is the output of the filter with transfer function `H` on the observation `Y` of total density `S`. -/
def IsFilter {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (Y : Span → Ω → ℝ) (S : ℝ → ℝ) (H : ℝ → ℂ) (Z : Span → Ω → ℝ) : Prop :=
  Transfer H ∧ ∀ I, Sym P (spec S) Y spanCas (Z I) (filtSym H I)

/-- The integral against a finite signed measure. -/
noncomputable def sint (h : SignedMeasure ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ u, f u ∂h.toJordanDecomposition.posPart) - ∫ u, f u ∂h.toJordanDecomposition.negPart

/-- Class M. `Z = h ∗ Y`: `Z(I) = ∫ Y(I - u) dh(u)` as a mean-square integral. -/
def IsConv {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (Y : Span → Ω → ℝ) (h : SignedMeasure ℝ) (Z : Span → Ω → ℝ) : Prop :=
  ∀ I, MemLp (Z I) 2 P ∧ ∀ A : Ω → ℝ, MemLp A 2 P → ∫ ω, A ω * Z I ω ∂P = sint h fun u => ∫ ω, A ω * Y (shift I u) ω ∂P

/-- The transfer function `∫ e^{-iuω} dh(u)` of a finite signed measure. -/
noncomputable def transferOf (h : SignedMeasure ℝ) (ω : ℝ) : ℂ :=
  ⟨sint h fun u => Real.cos (u * ω), -sint h fun u => Real.sin (u * ω)⟩

/-- The unit impulse. -/
noncomputable def impulse : SignedMeasure ℝ :=
  (Measure.dirac (0 : ℝ)).toSignedMeasure

/-- `Y' = Z + n` realises `θ₁`: `n` is independent of `(s, Y₂)`, `(s, Y₂)` has the joint law `L₂` and `(s, Y')` the joint law `L₁`. -/
structure Realises {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (x : ℝ → Ω → ℝ) (Y₂ Z n : Span → Ω → ℝ)
    (L₁ L₂ : Measure ((ℝ → ℝ) × (Span → ℝ))) : Prop where
  prob : IsProbabilityMeasure P
  meas_x : ∀ t, Measurable (x t)
  meas_Y : ∀ I, Measurable (Y₂ I)
  meas_Z : ∀ I, Measurable (Z I)
  meas_n : ∀ I, Measurable (n I)
  indep : IndepFun (KF003.path n) (fun ω => (KF003.path x ω, KF003.path Y₂ ω)) P
  law₂ : jointLaw P x Y₂ = L₂
  law₁ : jointLaw P x (fun I ω => Z I ω + n I ω) = L₁

/-- Class L. The same with `Z` linear in `Y₂`: every `Z(I)` is in the mean-square closed linear span of `Y₂`. -/
structure LinGarbling {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (x : ℝ → Ω → ℝ) (Y₂ Z n : Span → Ω → ℝ)
    (L₁ L₂ : Measure ((ℝ → ℝ) × (Span → ℝ))) : Prop extends Realises P x Y₂ Z n L₁ L₂ where
  linear : ∀ I, Near P Y₂ (Z I)

end RLT.KF005
