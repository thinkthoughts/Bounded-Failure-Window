-- FS03: GL-L2 with joint independence replaced by the two separate independences, which is FALSE (NC-G01).
-- The registered proof cannot be applied: the field `indep` asks for independence of the pair, and `h1` is
-- independence of `s` alone.
import RltKf003.Garbling
open RLT.KF003 MeasureTheory ProbabilityTheory
theorem fs03 {Ω S O₂ V O₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace O₂] [MeasurableSpace V]
    [MeasurableSpace O₁] {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Ω → S} {Y₂ : Ω → O₂} {U : Ω → V} {Y' : Ω → O₁}
    {Z : Ω → ℝ} (hs : Measurable s) (hY : Measurable Y₂) (hU : Measurable U) (hY' : Measurable Y')
    (h1 : IndepFun U s μ) (_h2 : IndepFun U Y₂ μ) (hle : sig Y' ≤ sig Y₂ ⊔ sig U)
    (hZm : Measurable[sig s] Z) (hZ : MemLp Z 2 μ) :
    mse μ (sig Y') Z ≥ mse μ (sig Y₂) Z := lemma76a_core ⟨hs, hY, hU, hY', h1, hle⟩ hZm hZ
