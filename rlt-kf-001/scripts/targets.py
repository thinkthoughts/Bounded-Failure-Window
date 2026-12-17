"""Shared names for RLT-KF-001. The targets are the statements of lean/Challenge.lean, in its order."""
PREFIX = "RLT.KF001."
TARGETS = [PREFIX + n for n in (
    "variance_den_pos", "V_den_pos", "excess_den_pos", "normal_form", "excess_identity", "one_lt_V_iff",
    "floor_lt_variance_iff_q", "floor_lt_variance_iff_gain", "V_zero", "V_two", "V_eq_one_iff")]
DEFINITIONS = [PREFIX + n for n in ("floorVar", "variance", "nu", "q", "V")]
CONTROLS = [PREFIX + "Controls." + n for n in (
    "nc01_numerator_coefficient", "nc02_denominator_coefficient", "nc03_nu_factor", "nc04_excess_denominator",
    "nc05_threshold_one", "nc06_threshold_three", "nc07_closed_threshold", "nc08_weak_both_sides", "nc09_nu_zero",
    "nc10_nu_negative", "nc11_gain_sign", "floor_lt_variance_iff_of_den_pos", "nc12_lambda_sign",
    "nc13_precision_zero")]
# export file -> (module, declarations)
EXPORTS = {
    "solution.ndjson": ("RltKf001.NormalForm", TARGETS),
    "challenge.ndjson": ("Challenge", TARGETS),
    "challenge-wrong.ndjson": ("ChallengeWrong", [PREFIX + "one_lt_V_iff"]),
    "controls.ndjson": ("RltKf001.NegativeControls", CONTROLS),
}
LEAN_TOOLCHAIN = "leanprover/lean4:v4.37.0"
THESIS_COMMIT = "99ff3d16c88d8a65b24cc32129a87c2230d97be3"
