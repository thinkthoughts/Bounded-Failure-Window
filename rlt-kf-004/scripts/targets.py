"""Shared names for RLT-KF-004. TARGETS are the registered statements (REGISTRATION.md section 4), in order;
lean/ChallengeH.lean states exactly these, admitted."""
PREFIX = "RLT.KF004."
ROWS = {
    "KE-G1": ["gaussian_of_near"], "KE-G2": ["exists_comb_le_mse"],
    "KE-H1": ["ae_zero_of_cas"], "KE-H2": ["dense_cas"],
    "KE-S1": ["signal_cross_moment"], "KE-S2": ["Model.mse_eq", "smoothing_error_comb", "smoothing_error_formula"],
    "KE-S3": ["hmap_lt", "ae_le_of_trig"],
    "KE-A1": ["exists_noise", "noise_stationary"], "KE-A2": ["Model.jointLaw_eq"],
    "KE-1": ["additive_of_dominates"], "KE-2": ["AdditiveLE.causal"], "KE-3": ["CausalLE.path"], "KE-4": ["dominates_of_path"],
    "KE-5": ["past_error_tendsto", "dominates_of_causal_levy"], "KE-T": ["theorem_7_6"], "KE-C1": ["filtering_error_le"],
    "KE-X1": ["exists_ou"], "KE-X2": ["ou_transform"], "KE-X3": ["exists_model"],
    "KE-B1": ["hidden_cov", "hidden_law"], "KE-B2": ["brownian_is_white"], "KE-B3": ["precision_ordered"],
}
TARGETS = [PREFIX + n for names in ROWS.values() for n in names]
DEFINITIONS = [PREFIX + n for n in (
    "comb", "Near", "spec", "Admissible", "SignalDensity", "hdens", "cas", "Span", "Span.last", "instPreorderSpan", "spanCos", "spanSin",
    "spanCas", "IsSignal", "IsNoise", "Model", "obs", "jointLaw", "Sym", "ouDens", "CausalLE", "PathLE", "AddNoise", "AdditiveLE", "pathComb")]
CONTROLS = [PREFIX + n for n in (
    "ncE01_no_signal", "ncE02_dependent_noise", "ncE03_one_time_laws", "ncE04_crossing", "ncE05_altered_density", "ncE06_flat_map",
    "ncE07_negative_density", "pcE_strict")]
WRONG = PREFIX + "theorem_7_6"
# Constants that occur in the registered statements, and the statements themselves as definitions, open every compared export.
# lean/RltKf004/CarrierCmd.lean says why.
STATEMENT_CONSTANTS = """
    AEMeasurable AddCommMonoidWithOne.toAddMonoidWithOne AddMonoidWithOne.toNatCast And Continuous
    ContinuousENorm.toENorm DFunLike.coe DivInvMonoid.toDiv ENNReal ENNReal.instAddCommMonoidWithOne
    ESeminormedAddMonoid.toContinuousENorm Eq Exists Filter.Eventually Filter.EventuallyEq Filter.Tendsto Filter.atTop
    Finset.sum Finsupp Finsupp.instFunLike Finsupp.support HAdd.hAdd HDiv.hDiv HMul.hMul HPow.hPow HSub.hSub
    HasCompactSupport Iff InnerProductSpace.toNormedSpace Inv.inv LE.le LT.lt List.TFAE List.cons List.nil Max.max
    Measurable MeasurableSpace MeasurableSpace.pi MeasureTheory.Integrable MeasureTheory.IsProbabilityMeasure
    MeasureTheory.Measure MeasureTheory.Measure.instFunLike MeasureTheory.Measure.instOuterMeasureClass
    MeasureTheory.Measure.map MeasureTheory.MeasureSpace.toMeasurableSpace MeasureTheory.MeasureSpace.volume
    MeasureTheory.MemLp MeasureTheory.ae MeasureTheory.integral Monoid.toNPow NNReal NNReal.toReal NPow.toPow Nat
    Nat.cast Nat.instAtLeastTwoHAddOfNat Nat.instNeZeroSucc Nat.instPreorder Ne Neg.neg
    NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing NonUnitalSeminormedRing.toSeminormedAddCommGroup
    NormedAddCommGroup.toSeminormedAddCommGroup NormedCommRing.toSeminormedCommRing OfNat.ofNat One.toOfNat1
    Pi.instZero ProbabilityTheory.IndepFun ProbabilityTheory.IsBrownianReal ProbabilityTheory.IsGaussianProcess
    ProbabilityTheory.gaussianReal Prod Prod.fst Prod.instMeasurableSpace Prod.snd PseudoMetricSpace.toUniformSpace
    RCLike.toInnerProductSpaceReal RLT.KF001D.IsSol RLT.KF003.mse RLT.KF003.obsField RLT.KF003.path RLT.KF003.sig Real
    Real.cos Real.exp Real.instAdd Real.instAddCommMonoid Real.instAddGroup Real.instDivInvMonoid Real.instInv
    Real.instLE Real.instLT Real.instMax Real.instMonoid Real.instMul Real.instNatCast Real.instNeg Real.instOne
    Real.instRCLike Real.instSub Real.instZero Real.lattice Real.measurableSpace Real.measureSpace
    Real.normedAddCommGroup Real.normedCommRing Real.pseudoMetricSpace Real.semiring Real.sin Real.sqrt Real.toNNReal
    SeminormedAddCommGroup.toSeminormedAddGroup SeminormedAddGroup.toESeminormedAddMonoid
    SeminormedAddGroup.toPseudoMetricSpace SeminormedCommRing.toNonUnitalSeminormedCommRing Semiring.toModule Set.Iic
    UniformSpace.toTopologicalSpace Zero.toOfNat0 abs instHAdd instHDiv instHMul instHPow instHSub instOfNatAtLeastTwo
    instOfNatNat nhds
""".split()
CARRIERS = [t.replace(PREFIX, PREFIX + "Carrier.", 1) for t in TARGETS]
OPENING = DEFINITIONS + STATEMENT_CONSTANTS
EXPORTS = {
    "solution.ndjson": ("RltKf004.Carriers", OPENING + CARRIERS + TARGETS),
    "challenge.ndjson": ("ChallengeHCarriers", OPENING + CARRIERS + TARGETS),
    "challenge-wrong.ndjson": ("ChallengeHWrong", OPENING + [WRONG]),
    "controls.ndjson": ("RltKf004.Controls", CONTROLS),
}
LEAN_TOOLCHAIN = "leanprover/lean4:v4.37.0"
THESIS_COMMIT = "99ff3d16c88d8a65b24cc32129a87c2230d97be3"
BASELINE_COMMIT = "261cabeddfa797a8f4319851a5c82b875e451247"
REGISTRATION_COMMIT = "70e81691ac290036d6fce03fe184c63e1d59ad9c"
