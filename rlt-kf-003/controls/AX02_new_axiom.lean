-- AX02: the same false statement postulated as an axiom, and a theorem resting on it. The audit must refuse both.
import RltKf003.Audit
namespace RLT.KF003
axiom wrong_direction : ∀ s Y₂ U Y' : Bool × Bool → Bool, Garbling Controls.fair s Y₂ U Y' →
    mse Controls.fair (sig Y') (Controls.bit ∘ s) ≤ mse Controls.fair (sig Y₂) (Controls.bit ∘ s)
theorem ax02 : False := Controls.ncG06_direction wrong_direction
end RLT.KF003
#kf_audit_g
