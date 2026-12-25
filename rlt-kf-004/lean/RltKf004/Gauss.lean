/-
RLT-KF-004, part 1: square-integrable families, their closed linear span, and Gaussian families (KE-G1, KE-G2).
-/
import RltKf004.Defs

namespace RLT.KF004

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

section Hilbert
variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ}

theorem memLp_comb (hX : ∀ i, MemLp (X i) 2 μ) (c : ι →₀ ℝ) : MemLp (comb X c) 2 μ :=
  memLp_finsetSum _ fun i _ => (hX i).const_mul (c i)

theorem inner_toLp {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ ω, f ω * g ω ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
  rw [h1, h2]
  simp [mul_comm]

theorem norm_toLp_sq {f : Ω → ℝ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ ω, f ω ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp]
  simp only [pow_two]

theorem toLp_comb (hX : ∀ i, MemLp (X i) 2 μ) (c : ι →₀ ℝ) :
    (memLp_comb hX c).toLp (comb X c) = c.sum fun i r => r • (hX i).toLp (X i) := by
  classical
  have key : ∀ s : Finset ι, ∀ h : MemLp (fun ω => ∑ i ∈ s, c i * X i ω) 2 μ,
      h.toLp _ = ∑ i ∈ s, c i • (hX i).toLp (X i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro h
      simp only [Finset.sum_empty]
      exact (MemLp.toLp_eq_toLp_iff h MemLp.zero).2 (by simp; rfl)
    | insert a s ha ih =>
      intro h
      have h1 : MemLp (fun ω => ∑ i ∈ s, c i * X i ω) 2 μ := memLp_finsetSum _ fun i _ => (hX i).const_mul (c i)
      rw [Finset.sum_insert ha, ← ih h1, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
      refine (MemLp.toLp_eq_toLp_iff _ _).2 (Eventually.of_forall fun ω => ?_)
      simp [Finset.sum_insert ha]
  exact key _ _

/-- The closed linear span of the classes of `X`. -/
noncomputable def clos (hX : ∀ i, MemLp (X i) 2 μ) : Submodule ℝ (Lp ℝ 2 μ) :=
  (Submodule.span ℝ (range fun i => (hX i).toLp (X i))).topologicalClosure

theorem near_iff (hX : ∀ i, MemLp (X i) 2 μ) {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) : Near μ X Z ↔ hZ.toLp Z ∈ clos hX := by
  have hd : ∀ c : ι →₀ ℝ, ∫ ω, (Z ω - comb X c ω) ^ 2 ∂μ = ‖hZ.toLp Z - c.sum fun i r => r • (hX i).toLp (X i)‖ ^ 2 := by
    intro c
    rw [← toLp_comb hX, ← MemLp.toLp_sub, norm_toLp_sq]
    rfl
  rw [clos, ← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  constructor
  · rintro ⟨-, h⟩ ε hε
    obtain ⟨c, hc⟩ := h ((ε / 2) ^ 2) (by positivity)
    refine ⟨_, (Finsupp.mem_span_range_iff_exists_finsupp).2 ⟨c, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    rw [hd] at hc
    have := abs_le_of_sq_le_sq' hc (by positivity)
    linarith [this.2]
  · intro h
    refine ⟨hZ, fun ε hε => ?_⟩
    obtain ⟨b, hb, hd'⟩ := h (√ε) (by positivity)
    obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hb
    refine ⟨c, ?_⟩
    rw [hd, ← Real.sq_sqrt hε.le]
    rw [dist_eq_norm] at hd'
    exact pow_le_pow_left₀ (norm_nonneg _) hd'.le 2

/-- A variable orthogonal to everything orthogonal to the family lies in the closed span. -/
theorem near_of_orth (hX : ∀ i, MemLp (X i) 2 μ) {Z : Ω → ℝ} (hZ : MemLp Z 2 μ)
    (h : ∀ A : Ω → ℝ, MemLp A 2 μ → (∀ i, ∫ ω, A ω * X i ω ∂μ = 0) → ∫ ω, A ω * Z ω ∂μ = 0) : Near μ X Z := by
  rw [near_iff hX hZ, clos, ← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro u hu
  have hu' : ∀ i, inner ℝ ((hX i).toLp (X i)) u = 0 := fun i => (Submodule.mem_orthogonal _ _).1 hu _ (Submodule.subset_span ⟨i, rfl⟩)
  have hm := Lp.memLp u
  have e : hm.toLp u = u := Lp.toLp_coeFn u hm
  rw [← e, inner_toLp]
  refine h _ hm fun i => ?_
  rw [← inner_toLp hm (hX i), e, real_inner_comm, hu']

/-- Orthogonal decomposition with respect to the closed span. -/
theorem exists_residual (hX : ∀ i, MemLp (X i) 2 μ) {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) :
    ∃ R : Ω → ℝ, MemLp R 2 μ ∧ (∀ i, ∫ ω, R ω * X i ω ∂μ = 0) ∧ Near μ X (fun ω => Z ω - R ω) := by
  have : CompleteSpace (clos hX) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set p := (clos hX).starProjection (hZ.toLp Z)
  have hp : p ∈ clos hX := Submodule.starProjection_apply_mem _ _
  have hr : hZ.toLp Z - p ∈ (clos hX)ᗮ := Submodule.sub_starProjection_mem_orthogonal _
  set r := hZ.toLp Z - p
  have hm := Lp.memLp r
  have e : hm.toLp r = r := Lp.toLp_coeFn r hm
  refine ⟨r, hm, fun i => ?_, ?_⟩
  · rw [← inner_toLp hm (hX i), e, real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hr _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩))
  · refine (near_iff hX (hZ.sub hm)).2 ?_
    rw [MemLp.toLp_sub hZ hm, e, sub_sub_cancel]
    exact hp

theorem near_self (i : ι) (hX : ∀ i, MemLp (X i) 2 μ) : Near μ X (X i) :=
  near_of_orth hX (hX i) fun _ _ h => h i

theorem Near.combo {κ : Type*} {Z : κ → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ) (h : ∀ k, Near μ X (Z k)) (c : κ →₀ ℝ) :
    Near μ X (comb Z c) := by
  have hZ : ∀ k, MemLp (Z k) 2 μ := fun k => (h k).1
  rw [near_iff hX (memLp_comb hZ c), toLp_comb hZ]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ((near_iff hX (hZ k)).1 (h k))

/-- A variable orthogonal to the family is orthogonal to its closed span. -/
theorem Near.orth (hX : ∀ i, MemLp (X i) 2 μ) {Z A : Ω → ℝ} (h : Near μ X Z) (hA : MemLp A 2 μ)
    (h0 : ∀ i, ∫ ω, A ω * X i ω ∂μ = 0) : ∫ ω, A ω * Z ω ∂μ = 0 := by
  have hz := (near_iff hX h.1).1 h
  rw [clos, ← Submodule.orthogonal_orthogonal_eq_closure] at hz
  rw [← inner_toLp hA h.1]
  refine (Submodule.mem_orthogonal _ _).1 hz _ ((Submodule.mem_orthogonal' _ _).2 fun u hu => ?_)
  induction hu using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact (inner_toLp hA (hX i)).trans (h0 i)
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul r x _ hx => rw [inner_smul_right, hx, mul_zero]

end Hilbert

section Gaussian
variable {ι κ Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ}

theorem memLp_of_gaussian (hG : IsGaussianProcess X μ) (i : ι) : MemLp (X i) 2 μ := (hG.hasGaussianLaw_eval i).memLp_two

theorem integral_comb (hG : IsGaussianProcess X μ) (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0) (c : ι →₀ ℝ) : ∫ ω, comb X c ω ∂μ = 0 := by
  have := hG.isProbabilityMeasure
  unfold comb
  rw [integral_finsetSum _ fun i _ => ((memLp_of_gaussian hG i).integrable one_le_two).const_mul _]
  simp [integral_const_mul, h0]

theorem comb_gaussian (hG : IsGaussianProcess X μ) (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0) (c : ι →₀ ℝ) :
    ∃ v : ℝ≥0, HasLaw (comb X c) (gaussianReal 0 v) μ := by
  have h1 : HasGaussianLaw (comb X c) μ := by
    have := (hG.hasGaussianLaw c.support).map (∑ i : c.support, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : c.support => ℝ) i)
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp [comb, ← Finset.sum_coe_sort c.support]
  have h2 := h1.map_eq_gaussianReal
  rw [integral_comb hG h0] at h2
  exact ⟨_, ⟨h1.aemeasurable, h2⟩⟩

/-- Mean-square limits of centred Gaussian combinations are centred Gaussian. -/
theorem Near.gaussian (hG : IsGaussianProcess X μ) (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0) {Z : Ω → ℝ} (h : Near μ X Z) :
    ∃ v : ℝ≥0, μ.map Z = gaussianReal 0 v := by
  have := hG.isProbabilityMeasure
  choose c hc using fun n : ℕ => h.2 ((1 : ℝ) / (n + 1)) (by positivity)
  choose v hv using fun n => comb_gaussian hG h0 (c n)
  have hm : ∀ n, MemLp (comb X (c n)) 2 μ := fun n => memLp_comb (memLp_of_gaussian hG) _
  have h2 : Tendsto (fun n => eLpNorm (comb X (c n) - Z) 2 μ) atTop (𝓝 0) := by
    have h3 : ∀ n, eLpNorm (comb X (c n) - Z) 2 μ = ENNReal.ofReal (√(∫ ω, (Z ω - comb X (c n) ω) ^ 2 ∂μ)) := fun n => by
      have hs := (hm n).sub h.1
      rw [← ENNReal.ofReal_toReal hs.eLpNorm_ne_top, ← Lp.norm_toLp _ hs, ← Real.sqrt_sq (norm_nonneg _), norm_toLp_sq]
      congr 2
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [Pi.sub_apply]; ring)
    simp only [h3]
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    rw [← Real.sqrt_zero]
    refine (Real.continuous_sqrt.tendsto _).comp ?_
    exact squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) hc tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero h2).exists_seq_tendsto_ae
  exact KF001D.gaussian_of_tendsto (fun n => hv (ns n)) hns

theorem Near.integral_eq_zero (hG : IsGaussianProcess X μ) (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0) {Z : Ω → ℝ} (h : Near μ X Z) :
    ∫ ω, Z ω ∂μ = 0 := by
  have := hG.isProbabilityMeasure
  have := h.orth (memLp_of_gaussian hG) (A := fun _ => 1) (memLp_const 1) fun i => by simpa using h0 i
  simpa using this

theorem dual_apply {J : Type*} [Fintype J] [DecidableEq J] (L : (J → ℝ) →L[ℝ] ℝ) (x : J → ℝ) : L x = ∑ i, L (Pi.single i 1) * x i := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (x i) : J → ℝ) = x i • Pi.single i 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul, mul_comm]

/-- A family whose finite linear combinations are Gaussian is a Gaussian family. -/
theorem isGaussianProcess_of_comb {Z : κ → Ω → ℝ} (hm : ∀ k, AEMeasurable (Z k) μ)
    (h : ∀ c : κ →₀ ℝ, ∃ (m : ℝ) (v : ℝ≥0), μ.map (comb Z c) = gaussianReal m v) : IsGaussianProcess Z μ := by
  classical
  refine ⟨fun I => ?_⟩
  have hI : AEMeasurable (fun ω => I.restrict (Z · ω)) μ := AEMeasurable.of_eval fun i => hm i
  refine ⟨hI, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.aemeasurable hI]
  set c : κ →₀ ℝ := Finsupp.onFinset I (fun k => if hk : k ∈ I then L (Pi.single ⟨k, hk⟩ 1) else 0) (by intro k hk; by_contra h; simp [h] at hk)
  obtain ⟨m, v, hv⟩ := h c
  refine ⟨m, v, ?_⟩
  rw [← hv]
  congr 1
  funext ω
  have h1 : comb Z c ω = ∑ k ∈ I, c k * Z k ω :=
    Finset.sum_subset Finsupp.support_onFinset_subset fun k _ hk => by rw [Finsupp.notMem_support_iff.1 hk, zero_mul]
  rw [h1, Function.comp_apply, dual_apply, ← Finset.sum_coe_sort I]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : c k = L (Pi.single k 1) := by simp [c]
  rw [h2]
  rfl

/-- KE-G1. Mean-square limits of finite combinations of a centred Gaussian family form a Gaussian family. -/
theorem gaussian_of_near (hG : IsGaussianProcess X μ) (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0) {Z : κ → Ω → ℝ} (h : ∀ k, Near μ X (Z k)) :
    IsGaussianProcess Z μ :=
  isGaussianProcess_of_comb (fun k => (h k).1.aestronglyMeasurable.aemeasurable) fun c =>
    let ⟨v, hv⟩ := (Near.combo (memLp_of_gaussian hG) h c).gaussian hG h0
    ⟨0, v, hv⟩

/-- KE-G2. For a centred Gaussian family the conditional mean is linear: finite combinations of the observations come
arbitrarily close to the mean-square error given their σ-field. -/
theorem exists_comb_le_mse {Y : κ → Ω → ℝ} {Z : Ω → ℝ} (hG : IsGaussianProcess X μ) (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hY : ∀ k, Near μ X (Y k)) (hm : ∀ k, Measurable (Y k)) (hZ : Near μ X Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : κ →₀ ℝ, ∫ ω, (Z ω - comb Y c ω) ^ 2 ∂μ ≤ KF003.mse μ (KF003.sig (KF003.path Y)) Z + ε := by
  have := hG.isProbabilityMeasure
  have hY2 : ∀ k, MemLp (Y k) 2 μ := fun k => (hY k).1
  obtain ⟨R, hR, hRo, hP⟩ := exists_residual hY2 hZ.1
  have hXL := memLp_of_gaussian hG
  -- the residual is in the closed span of the Gaussian family
  have hRn : Near μ X R := by
    refine near_of_orth hXL hR fun A hA hA0 => ?_
    have h1 : ∫ ω, A ω * (Z ω - R ω) ∂μ = 0 := hP.orth hY2 hA fun k => (hY k).orth hXL hA hA0
    have h2 : ∫ ω, A ω * Z ω ∂μ = 0 := hZ.orth hXL hA hA0
    have h3 : ∫ ω, A ω * (Z ω - R ω) ∂μ = ∫ ω, A ω * Z ω ∂μ - ∫ ω, A ω * R ω ∂μ := by
      refine Eq.trans ?_ (integral_sub (hA.integrable_mul hZ.1) (hA.integrable_mul hR))
      exact integral_congr_ae (Eventually.of_forall fun ω => mul_sub _ _ _)
    linarith
  have hGY : IsGaussianProcess (Sum.elim (fun _ : Unit => R) Y) μ := gaussian_of_near hG h0 (by rintro (_ | k); exacts [hRn, hY k])
  have hR0 : ∫ ω, R ω ∂μ = 0 := hRn.integral_eq_zero hG h0
  have hind := hGY.indepFun_of_covariance_eq_zero (fun _ => hR.aestronglyMeasurable.aemeasurable) (fun k => (hm k).aemeasurable) fun _ k => by
    rw [covariance_eq_sub hR (hY2 k)]
    simp only [Pi.mul_apply]
    rw [hRo k, hR0, zero_mul, sub_zero]
  -- lower bound for the conditional mean
  have hle : KF003.sig (KF003.path Y) ≤ mΩ := (Measurable.of_eval hm).comap_le
  set W := μ[Z|KF003.sig (KF003.path Y)]
  have hW : MemLp W 2 μ := hZ.1.condExp one_le_two
  have hWm : Measurable[KF003.sig (KF003.path Y)] W := stronglyMeasurable_condExp.measurable
  obtain ⟨φ, hφ, hφW⟩ := hWm.exists_eq_measurable_comp
  have hRW : ∫ ω, R ω * W ω ∂μ = 0 := by
    have h1 : IndepFun R W μ := by
      have := hind.comp (φ := fun f => f ()) (ψ := φ) (measurable_pi_apply (X := fun _ : Unit => ℝ) ()) hφ
      rw [hφW]
      exact this
    rw [h1.integral_fun_mul_eq_mul_integral hR.aestronglyMeasurable hW.aestronglyMeasurable, hR0, zero_mul]
  have hRP : ∫ ω, R ω * (Z ω - R ω) ∂μ = 0 := hP.orth hY2 hR hRo
  have hlow : ∫ ω, R ω ^ 2 ∂μ ≤ KF003.mse μ (KF003.sig (KF003.path Y)) Z := by
    have hPW : MemLp (fun ω => (Z ω - R ω) - W ω) 2 μ := (hZ.1.sub hR).sub hW
    have e : KF003.mse μ (KF003.sig (KF003.path Y)) Z
        = ∫ ω, R ω ^ 2 ∂μ + 2 * (∫ ω, R ω * (Z ω - R ω) ∂μ - ∫ ω, R ω * W ω ∂μ) + ∫ ω, ((Z ω - R ω) - W ω) ^ 2 ∂μ := by
      have i1 := hR.integrable_mul (hZ.1.sub hR)
      have i2 := hR.integrable_mul hW
      have a1 := integral_sub i1 i2
      have a2 := integral_add hR.integrable_sq ((i1.sub i2).const_mul 2)
      have a3 := integral_add (hR.integrable_sq.add ((i1.sub i2).const_mul 2)) hPW.integrable_sq
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, integral_const_mul] at a1 a2 a3
      rw [← a1, ← a2, ← a3]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [W]
      ring
    rw [e, hRP, hRW]
    have : 0 ≤ ∫ ω, ((Z ω - R ω) - W ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    linarith
  -- approximate the projection
  obtain ⟨c, hc⟩ := hP.2 ε hε
  refine ⟨c, ?_⟩
  have hcm := memLp_comb hY2 c
  have h1 : ∫ ω, R ω * (Z ω - R ω - comb Y c ω) ∂μ = 0 := by
    have hcY : ∫ ω, R ω * comb Y c ω ∂μ = 0 := (Near.combo hY2 (fun k => near_self k hY2) c).orth hY2 hR hRo
    have : ∫ ω, R ω * (Z ω - R ω - comb Y c ω) ∂μ = ∫ ω, R ω * (Z ω - R ω) ∂μ - ∫ ω, R ω * comb Y c ω ∂μ := by
      refine Eq.trans ?_ (integral_sub (hR.integrable_mul (hZ.1.sub hR)) (hR.integrable_mul hcm))
      exact integral_congr_ae (Eventually.of_forall fun ω => mul_sub _ _ _)
    rw [this, hRP, hcY, sub_zero]
  have hD : MemLp (fun ω => Z ω - R ω - comb Y c ω) 2 μ := (hZ.1.sub hR).sub hcm
  have e : ∫ ω, (Z ω - comb Y c ω) ^ 2 ∂μ
      = ∫ ω, R ω ^ 2 ∂μ + 2 * ∫ ω, R ω * (Z ω - R ω - comb Y c ω) ∂μ + ∫ ω, (Z ω - R ω - comb Y c ω) ^ 2 ∂μ := by
    have i1 := hR.integrable_mul hD
    have a2 := integral_add hR.integrable_sq (i1.const_mul 2)
    have a3 := integral_add (hR.integrable_sq.add (i1.const_mul 2)) hD.integrable_sq
    simp only [Pi.mul_apply, Pi.add_apply, integral_const_mul] at a2 a3
    rw [← a2, ← a3]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    ring
  rw [e, h1]
  linarith

theorem integral_dual [hμ : IsProbabilityMeasure μ] {I : Finset ι} [DecidableEq I] (L : (I → ℝ) →L[ℝ] ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0) : ∫ ω, L (I.restrict (X · ω)) ∂μ = 0 := by
  have hL : ∀ ω, L (I.restrict (X · ω)) = ∑ i : I, L (Pi.single i 1) * X i ω := fun ω => dual_apply L _
  simp_rw [hL]
  rw [integral_finsetSum (f := fun (i : I) ω => L (Pi.single i 1) * X i ω) _ fun i _ => ((hX i).integrable one_le_two).const_mul _]
  simp [integral_const_mul, h0]

theorem integral_dual_sq {I : Finset ι} [DecidableEq I] (L : (I → ℝ) →L[ℝ] ℝ) (hX : ∀ i, MemLp (X i) 2 μ) :
    ∫ ω, L (I.restrict (X · ω)) ^ 2 ∂μ = ∑ i : I, ∑ j : I, L (Pi.single i 1) * L (Pi.single j 1) * ∫ ω, X i ω * X j ω ∂μ := by
  have hL : ∀ ω, L (I.restrict (X · ω)) ^ 2 = ∑ i : I, ∑ j : I, L (Pi.single i 1) * L (Pi.single j 1) * (X i ω * X j ω) := fun ω => by
    have : L (I.restrict (X · ω)) = ∑ i : I, L (Pi.single i 1) * X i ω := dual_apply L _
    rw [this, pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hi : ∀ i j : I, Integrable (fun ω => L (Pi.single i 1) * L (Pi.single j 1) * (X i ω * X j ω)) μ :=
    fun i j => ((hX i).integrable_mul (hX j)).const_mul _
  simp_rw [hL]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- The joint law of a centred Gaussian family is determined by its covariances. -/
theorem gaussian_law_eq {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {μ' : Measure Ω'} {X' : ι → Ω' → ℝ} (hG : IsGaussianProcess X μ)
    (hG' : IsGaussianProcess X' μ') (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0) (h0' : ∀ i, ∫ ω, X' i ω ∂μ' = 0) (hm : ∀ i, Measurable (X i))
    (hm' : ∀ i, Measurable (X' i)) (hc : ∀ i j, ∫ ω, X i ω * X j ω ∂μ = ∫ ω, X' i ω * X' j ω ∂μ') :
    μ.map (fun ω i => X i ω) = μ'.map (fun ω i => X' i ω) := by
  have := hG.isProbabilityMeasure
  have := hG'.isProbabilityMeasure
  have hM : Measurable fun ω i => X i ω := Measurable.of_eval hm
  have hM' : Measurable fun ω i => X' i ω := Measurable.of_eval hm'
  have hlim := isProjectiveLimit_map (P := μ) (X := X) hM.aemeasurable
  have hlim' := isProjectiveLimit_map (P := μ') (X := X') hM'.aemeasurable
  have hfin : (fun I : Finset ι => μ.map (fun ω => I.restrict (X · ω))) = fun I : Finset ι => μ'.map (fun ω => I.restrict (X' · ω)) := by
    funext I
    have hr : Measurable fun ω => I.restrict (X · ω) := Measurable.of_eval fun i => hm i
    have hr' : Measurable fun ω => I.restrict (X' · ω) := Measurable.of_eval fun i => hm' i
    have := (hG.hasGaussianLaw I).isGaussian_map
    have := (hG'.hasGaussianLaw I).isGaussian_map
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq]
    classical
    have hQ := memLp_of_gaussian hG
    have hQ' := memLp_of_gaussian hG'
    have hLm : AEStronglyMeasurable L (μ.map fun ω => I.restrict (X · ω)) := L.continuous.aestronglyMeasurable
    have hLm' : AEStronglyMeasurable L (μ'.map fun ω => I.restrict (X' · ω)) := L.continuous.aestronglyMeasurable
    have m1 : ∫ x, L x ∂(μ.map fun ω => I.restrict (X · ω)) = 0 := by rw [integral_map hr.aemeasurable hLm]; exact integral_dual L hQ h0
    have m2 : ∫ x, L x ∂(μ'.map fun ω => I.restrict (X' · ω)) = 0 := by rw [integral_map hr'.aemeasurable hLm']; exact integral_dual L hQ' h0'
    have v1 : Var[L; μ.map fun ω => I.restrict (X · ω)] = Var[L; μ'.map fun ω => I.restrict (X' · ω)] := by
      rw [variance_of_integral_eq_zero hLm.aemeasurable m1, variance_of_integral_eq_zero hLm'.aemeasurable m2,
        integral_map (φ := fun ω => I.restrict (X · ω)) hr.aemeasurable (f := fun x => L x ^ 2) (hLm.pow 2),
        integral_map (φ := fun ω => I.restrict (X' · ω)) hr'.aemeasurable (f := fun x => L x ^ 2) (hLm'.pow 2),
        integral_dual_sq L hQ, integral_dual_sq L hQ']
      simp only [hc]
    rw [integral_complex_ofReal, integral_complex_ofReal, m1, m2, v1]
  rw [hfin] at hlim
  exact hlim.unique hlim'

end Gaussian

end RLT.KF004
