-- FS02: the FALSE direction (NC-G06), with the proof of the true one offered for it.
import RltKf003.Garbling
open RLT.KF003 MeasureTheory
theorem fs02 {Ω S O₂ V O₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace O₂] [MeasurableSpace V]
    [MeasurableSpace O₁] {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Ω → S} {Y₂ : Ω → O₂} {U : Ω → V} {Y' : Ω → O₁}
    {Z : Ω → ℝ} (h : Garbling μ s Y₂ U Y') (hZm : Measurable[sig s] Z) (hZ : MemLp Z 2 μ) :
    mse μ (sig Y') Z ≤ mse μ (sig Y₂) Z := lemma76a_core h hZm hZ
