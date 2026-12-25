/-
RLT-KF-004, definitions: every definition that occurs in a registered statement, in one file and in the order of ChallengeH.lean.
The model is that of REGISTRATION.md, section 3.
-/
import RltKf004.Basic

namespace RLT.KF004

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

/-- A finite linear combination of the members of a family. -/
noncomputable def comb {ι Ω : Type*} (X : ι → Ω → ℝ) (c : ι →₀ ℝ) : Ω → ℝ :=
  fun ω => ∑ i ∈ c.support, c i * X i ω

/-- `Z` is square-integrable and a mean-square limit of finite linear combinations of the family `X`. -/
def Near {ι Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (X : ι → Ω → ℝ) (Z : Ω → ℝ) : Prop :=
  MemLp Z 2 μ ∧ ∀ ε > 0, ∃ c : ι →₀ ℝ, ∫ ω, (Z ω - comb X c ω) ^ 2 ∂μ ≤ ε

/-- The spectral measure `S(ω) dω / 2π` of a density. -/
noncomputable def spec (S : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun ω => ENNReal.ofReal (S ω / (2 * Real.pi))

/-- Admissible noise densities: measurable, nonnegative, even, with `∫ S/(1+ω²) < ∞`. Every constant (white noise) and every
integrable density qualifies. -/
structure Admissible (S : ℝ → ℝ) : Prop where
  meas : Measurable S
  nonneg : ∀ ω, 0 ≤ S ω
  even : ∀ ω, S (-ω) = S ω
  integrable : Integrable fun ω => S ω / (1 + ω ^ 2)

/-- Densities of an ordinary (pointwise defined) stationary signal: measurable, nonnegative, even and integrable. -/
structure SignalDensity (S : ℝ → ℝ) : Prop where
  meas : Measurable S
  nonneg : ∀ ω, 0 ≤ S ω
  even : ∀ ω, S (-ω) = S ω
  integrable : Integrable S

/-- The error density `h = S_s S / (S_s + S)`. -/
noncomputable def hdens (Ss S : ℝ → ℝ) (ω : ℝ) : ℝ :=
  Ss ω * S ω / (Ss ω + S ω)

/-- `cos(aω) + sin(aω)`. -/
noncomputable def cas (a ω : ℝ) : ℝ :=
  Real.cos (a * ω) + Real.sin (a * ω)

/-- An oriented time interval. The order is that of the right ends, so that `Iic ⟨a, t⟩`, `a ≤ t`, holds the intervals up to `t`. -/
structure Span where
  left : ℝ
  right : ℝ

/-- The later end of an interval. -/
noncomputable def Span.last (I : Span) : ℝ :=
  max I.left I.right

noncomputable instance : Preorder Span := Preorder.lift Span.last

/-- Cosine transform of the signed indicator of an interval. -/
noncomputable def spanCos (I : Span) (ω : ℝ) : ℝ :=
  ∫ u in I.left..I.right, Real.cos (u * ω)

/-- Sine transform of the signed indicator of an interval. -/
noncomputable def spanSin (I : Span) (ω : ℝ) : ℝ :=
  ∫ u in I.left..I.right, Real.sin (u * ω)

/-- The symbol of an interval: `spanCos + spanSin`. -/
noncomputable def spanCas (I : Span) (ω : ℝ) : ℝ :=
  ∫ u in I.left..I.right, cas u ω

/-- The signal: centred, Gaussian, with continuous paths and spectral density `Ss`; hence stationary. -/
structure IsSignal {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (s : ℝ → Ω → ℝ) (Ss : ℝ → ℝ) : Prop where
  dens : SignalDensity Ss
  meas : ∀ t, Measurable (s t)
  cont : ∀ ω, Continuous fun t => s t ω
  gauss : IsGaussianProcess s μ
  mean : ∀ t, ∫ ω, s t ω ∂μ = 0
  cov : ∀ t r, ∫ ω, s t ω * s r ω ∂μ = ∫ ω, Real.cos ((t - r) * ω) ∂spec Ss

/-- The noise, integrated over intervals: centred, Gaussian, with spectral density `S`. A constant density is white noise. -/
structure IsNoise {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (N : Span → Ω → ℝ) (S : ℝ → ℝ) : Prop where
  dens : Admissible S
  meas : ∀ I, Measurable (N I)
  gauss : IsGaussianProcess N μ
  mean : ∀ I, ∫ ω, N I ω ∂μ = 0
  cov : ∀ I J, ∫ ω, N I ω * N J ω ∂μ = ∫ ω, (spanCos I ω * spanCos J ω + spanSin I ω * spanSin J ω) ∂spec S

/-- Signal and noise, independent as processes. -/
structure Model {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (s : ℝ → Ω → ℝ) (N : Span → Ω → ℝ) (Ss S : ℝ → ℝ) : Prop where
  signal : IsSignal μ s Ss
  noise : IsNoise μ N S
  indep : IndepFun (KF003.path s) (KF003.path N) μ

/-- The integrated observation over an interval: the integral of the signal plus the integrated noise. -/
noncomputable def obs {Ω : Type*} (s : ℝ → Ω → ℝ) (N : Span → Ω → ℝ) : Span → Ω → ℝ :=
  fun I ω => (∫ u in I.left..I.right, s u ω) + N I ω

/-- The joint process law of signal and observation. -/
noncomputable def jointLaw {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (s : ℝ → Ω → ℝ) (Y : Span → Ω → ℝ) :
    Measure ((ℝ → ℝ) × (Span → ℝ)) :=
  μ.map fun ω => (KF003.path s ω, KF003.path Y ω)

/-- `Z` is the functional with symbol `p` of a family `X` with symbols `x`: the pair `(Z, p)` is in the closed span of the pairs
`(X i, x i)`, expressed through orthogonality. -/
def Sym {ι Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ρ : Measure ℝ) (X : ι → Ω → ℝ) (x : ι → ℝ → ℝ) (Z : Ω → ℝ) (p : ℝ → ℝ) : Prop :=
  MemLp Z 2 μ ∧ MemLp p 2 ρ ∧ ∀ (A : Ω → ℝ) (a : ℝ → ℝ), MemLp A 2 μ → MemLp a 2 ρ →
    (∀ i, ∫ ω, A ω * X i ω ∂μ = ∫ ω, a ω * x i ω ∂ρ) → ∫ ω, A ω * Z ω ∂μ = ∫ ω, a ω * p ω ∂ρ

/-- The Ornstein-Uhlenbeck density `2Σ/(λ² + ω²)`. -/
noncomputable def ouDens (lam Sig : ℝ) (ω : ℝ) : ℝ :=
  2 * Sig / (lam ^ 2 + ω ^ 2)

/-- (i) Definition 7.1 for joint laws: `L₁ ⪯c L₂`, some causal garbling of an observation with law `L₂` has law `L₁`. -/
def CausalLE (L₁ L₂ : Measure ((ℝ → ℝ) × (Span → ℝ))) : Prop :=
  ∃ (Ω V : Type) (_mΩ : MeasurableSpace Ω) (_mV : MeasurableSpace V) (P : Measure Ω) (x : ℝ → Ω → ℝ) (Y₂ Y' : Span → Ω → ℝ) (U : Ω → V),
    IsProbabilityMeasure P ∧ KF003.CausalGarbling P (KF003.path x) Y₂ U Y' ∧ jointLaw P x Y₂ = L₂ ∧ jointLaw P x Y' = L₁

/-- (iv) The whole path of an observation with law `L₁` is a garbling of the whole path of one with law `L₂`. -/
def PathLE (L₁ L₂ : Measure ((ℝ → ℝ) × (Span → ℝ))) : Prop :=
  ∃ (Ω V : Type) (_mΩ : MeasurableSpace Ω) (_mV : MeasurableSpace V) (P : Measure Ω) (x : ℝ → Ω → ℝ) (Y₂ Y' : Span → Ω → ℝ) (U : Ω → V),
    IsProbabilityMeasure P ∧ KF003.Garbling P (KF003.path x) (KF003.path Y₂) U (KF003.path Y') ∧
      jointLaw P x Y₂ = L₂ ∧ jointLaw P x Y' = L₁

/-- (iii) with a prescribed density: `L₁` arises from `L₂` by adding an independent stationary Gaussian noise of density `D`. -/
def AddNoise (D : ℝ → ℝ) (L₁ L₂ : Measure ((ℝ → ℝ) × (Span → ℝ))) : Prop :=
  ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (x : ℝ → Ω → ℝ) (Y₂ ξ : Span → Ω → ℝ),
    IsProbabilityMeasure P ∧ (∀ t, Measurable (x t)) ∧ (∀ I, Measurable (Y₂ I)) ∧ IsNoise P ξ D ∧
      IndepFun (KF003.path ξ) (fun ω => (KF003.path x ω, KF003.path Y₂ ω)) P ∧
      jointLaw P x Y₂ = L₂ ∧ jointLaw P x (fun I ω => Y₂ I ω + ξ I ω) = L₁

/-- (iii) Some independent stationary Gaussian noise turns `L₂` into `L₁`. -/
def AdditiveLE (L₁ L₂ : Measure ((ℝ → ℝ) × (Span → ℝ))) : Prop :=
  ∃ D : ℝ → ℝ, AddNoise D L₁ L₂

/-- The combination as a function of the signal path. -/
noncomputable def pathComb (c : ℝ →₀ ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ t ∈ c.support, c t * f t

end RLT.KF004
