"""Shared names for RLT-KF-001D. TARGETS are the registered statements (REGISTRATION.md section 3), in order;
lean/ChallengeD.lean states exactly these, admitted."""
PREFIX = "RLT.KF001D."
ROWS = {
    "KD-W1": ["mild_isSol"], "KD-W2": ["IsSol.eq_mild"], "KD-W3": ["filter_causal"],
    "KD-E1": ["error_equation"], "KD-E2": ["error_equation_printed"],
    "KD-N1": ["driving_of_cross"], "KD-N2": ["driving_errorNoise"],
    "KD-V1": ["mean_solution"], "KD-V2": ["variance_solution", "error_variance"],
    "KD-V3": ["tendsto_mean", "tendsto_variance", "IsSol.sub_eq", "tendsto_error_variance"],
    "KD-L1": ["law_solution"], "KD-S1": ["stationary_exists"], "KD-S2": ["stationary_unique"], "KD-S3": ["tendsto_law"],
    "KD-F1": ["half_ratio_eq_variance"], "KD-F2": ["proposition_3_1", "stationary_variance"], "KD-F3": ["uncorrected_floor"],
    "KD-F4": ["tendsto_variance_floor"], "KD-F5": ["tendsto_variance_high"],
    "KD-F6": ["stationary_variance_normal_form", "stationary_variance_gStar"],
    "KD-X1": ["exists_brownian"], "KD-X2": ["exists_relay"],
}
TARGETS = [PREFIX + n for names in ROWS.values() for n in names]
DEFINITIONS = [PREFIX + n for n in ("cint", "wint", "IsSol", "mild", "Driving", "noisePart", "ouVar", "noiseVar", "Relay",
                                    "errorNoise")]
CONTROLS = [PREFIX + "no_stationary", PREFIX + "le_noiseVar"] + [PREFIX + "Controls." + n for n in (
    "ncD01_correlated", "ncD02_factor_two", "ncD02_process_intensity", "ncD03_gain", "ncD03_precision",
    "ncD05_not_yet_stationary", "ncD05_initial_dropped", "ncD06_correlated_start", "ncD07_no_pointwise_value",
    "ncD08_ordinary_noise", "pcD1_printed", "pcD2_stationary_exists")]
WRONG = PREFIX + "proposition_3_1"
# Constants that occur in the registered statements, and the statements themselves as definitions, open every compared export.
# lean/RltKf001D/CarrierCmd.lean says why.
STATEMENT_CONSTANTS = """
    AEMeasurable AddCommMonoidWithOne.toAddMonoidWithOne AddMonoidWithOne.toNatCast And BorelSpace.opensMeasurable
    Continuous ContinuousENorm.toENorm DivInvMonoid.toDiv ENNReal ENNReal.instAddCommMonoidWithOne
    ESeminormedAddMonoid.toContinuousENorm Eq Exists Filter.Eventually Filter.Tendsto Filter.atTop HAdd.hAdd HDiv.hDiv
    HMul.hMul HPow.hPow HSub.hSub Iff InnerProductSpace.toNormedSpace Inv.inv LE.le LT.lt Measurable MeasurableSpace
    MeasurableSpace.pi MeasureTheory.Integrable MeasureTheory.IsProbabilityMeasure MeasureTheory.Measure
    MeasureTheory.Measure.conv MeasureTheory.Measure.instFunLike MeasureTheory.Measure.instOuterMeasureClass
    MeasureTheory.Measure.map MeasureTheory.MemLp MeasureTheory.TendstoInDistribution MeasureTheory.ae
    MeasureTheory.integral Min.min Monoid.toNPow NNReal NNReal.instPartialOrder NNReal.instSemilatticeInf
    NNReal.instTopologicalSpace NNReal.toReal NPow.toPow Nat Nat.instAtLeastTwoHAddOfNat Nat.instNeZeroSucc Ne Neg.neg
    NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing NonUnitalSeminormedRing.toSeminormedAddCommGroup
    NormedAddCommGroup.toSeminormedAddCommGroup NormedCommRing.toSeminormedCommRing OfNat.ofNat One.toOfNat1
    PartialOrder.toPreorder Preorder.toLE ProbabilityTheory.IndepFun ProbabilityTheory.IsBrownianReal
    ProbabilityTheory.IsGaussianProcess ProbabilityTheory.gaussianReal
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal ProbabilityTheory.variance Prod Prod.instMeasurableSpace
    Prod.mk PseudoMetricSpace.toUniformSpace RCLike.toInnerProductSpaceReal RLT.KF001.V RLT.KF001.floorVar
    RLT.KF001.nu RLT.KF001.q RLT.KF001.variance RLT.KF001C.gStar RLT.KF001C.sigStar Real Real.borelSpace Real.exp
    Real.instAdd Real.instAddCommMonoid Real.instAddMonoid Real.instDivInvMonoid Real.instInv Real.instLE Real.instLT
    Real.instMonoid Real.instMul Real.instNatCast Real.instNeg Real.instOne Real.instPreorder Real.instRCLike
    Real.instSub Real.instZero Real.measurableSpace Real.normedAddCommGroup Real.normedCommRing Real.pseudoMetricSpace
    Real.semiring Real.sqrt Real.toNNReal SemilatticeInf.toMin SeminormedAddCommGroup.toSeminormedAddGroup
    SeminormedAddGroup.toESeminormedAddMonoid SeminormedAddGroup.toPseudoMetricSpace
    SeminormedCommRing.toNonUnitalSeminormedCommRing Semiring.toModule Set.Ioi UniformSpace.toTopologicalSpace
    Zero.toOfNat0 id instHAdd instHDiv instHMul instHPow instHSub instOfNatAtLeastTwo instOfNatNat nhds nhdsWithin
""".split()
CARRIERS = [t.replace(PREFIX, PREFIX + "Carrier.", 1) for t in TARGETS]
OPENING = DEFINITIONS + STATEMENT_CONSTANTS
EXPORTS = {
    "solution.ndjson": ("RltKf001D.Carriers", OPENING + CARRIERS + TARGETS),
    "challenge.ndjson": ("ChallengeDCarriers", OPENING + CARRIERS + TARGETS),
    "challenge-wrong.ndjson": ("ChallengeDWrong", OPENING + [WRONG]),
    "controls.ndjson": ("RltKf001D.Controls", CONTROLS),
}
LEAN_TOOLCHAIN = "leanprover/lean4:v4.37.0"
THESIS_COMMIT = "99ff3d16c88d8a65b24cc32129a87c2230d97be3"
BASELINE_COMMIT = "d2e68b4b247b2fd615e78ebad6392014fa357502"
REGISTRATION_COMMIT = "f0d3f899d9314918c1aaed74a954698866637f18"
