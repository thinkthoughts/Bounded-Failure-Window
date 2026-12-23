-- AX01: the direction control NC-G06 (false) admitted with `sorry`. Lean accepts it with a warning; the audit must refuse it.
import RltKf003.Audit
namespace RLT.KF003
theorem ax01 : ∀ s Y₂ U Y' : Bool × Bool → Bool, Garbling Controls.fair s Y₂ U Y' →
    mse Controls.fair (sig Y') (Controls.bit ∘ s) ≤ mse Controls.fair (sig Y₂) (Controls.bit ∘ s) := sorry
end RLT.KF003
#kf_audit_g
