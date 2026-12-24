-- FS02: Proposition 3.1 without independence of the two noises, which is FALSE (NC-D01), with the registered proof.
-- Where that independence is required, the independence of the initial values is offered.
import RltKf001D.Relay
open RLT.KF001D MeasureTheory ProbabilityTheory
open scoped NNReal
theorem fs02 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam Sig Pi G : ℝ} {s₀ r₀ : Ω → ℝ}
    {Wp Ws s Z r : ℝ≥0 → Ω → ℝ} (h : Relay lam Sig Pi G P s₀ r₀ Wp Ws s Z r) (hl : 0 < lam) (hSig : 0 < Sig) (hPi : 0 < Pi) (hG : 0 ≤ G)
    (hi0 : IndepFun (fun ω => (s₀ ω, r₀ ω)) (fun ω => (fun t => Wp t ω, fun t => Ws t ω)) P)
    (h0 : AEMeasurable (fun ω => r₀ ω - s₀ ω) P) :
    (∀ t, P.map (fun ω => r t ω - s t ω) = P.map (fun ω => r₀ ω - s₀ ω)) ↔
      P.map (fun ω => r₀ ω - s₀ ω) = gaussianReal 0 (RLT.KF001.variance lam Sig Pi G).toNNReal :=
  proposition_3_1 h hl hSig hPi hG hi0 hi0 h0
