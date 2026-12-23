-- FS01: a TRUE statement (GL-L2) with a script that cannot prove it: monotonicity alone does not order σ(Y') and σ(Y₂).
-- Lean must reject the script. The rejection says nothing about the statement, which is proved in Garbling.lean.
import RltKf003.Garbling
open RLT.KF003 MeasureTheory
theorem fs01 {Ω S O₂ V O₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace O₂] [MeasurableSpace V]
    [MeasurableSpace O₁] {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Ω → S} {Y₂ : Ω → O₂} {U : Ω → V} {Y' : Ω → O₁}
    {Z : Ω → ℝ} (h : Garbling μ s Y₂ U Y') (_hZm : Measurable[sig s] Z) (hZ : MemLp Z 2 μ) :
    mse μ (sig Y') Z ≥ mse μ (sig Y₂) Z := mse_antitone h.le_sup h.obs.comap_le hZ
