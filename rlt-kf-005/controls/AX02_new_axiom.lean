-- AX02: the same false statement postulated as an axiom, and a theorem resting on it. The audit must refuse both.
import RltKf005.Audit
namespace RLT.KF005
axiom impulse_even_in_sign : -impulse = impulse
theorem ax02 : False := impulse_ne_neg impulse_even_in_sign
end RLT.KF005
#kf_audit_i
