/-
RLT-KF-004, part 10: registered negative controls NC-E01 to NC-E07, as formal counterexamples, and one positive control.
-/
import RltKf004.Levy
import RltKf004.Bridge

namespace RLT.KF004

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

/-- The zero signal, of density zero, on any space that carries a noise. -/
theorem model_zero {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {N : Span → Ω → ℝ} {S : ℝ → ℝ} (h : IsNoise P N S) :
    Model P (fun _ _ => 0) N (fun _ => 0) S where
  signal :=
    { dens := ⟨measurable_const, fun _ => le_rfl, fun _ => rfl, integrable_zero _ _ _⟩
      meas := fun _ => measurable_const
      cont := fun _ => continuous_const
      gauss := gaussian_of_near h.gauss h.mean fun _ => near_of_orth h.memLp MemLp.zero fun _ _ _ => by simp
      mean := fun _ => by simp
      cov := fun t r => by simp [spec] }
  noise := h
  indep := have := h.gauss.isProbabilityMeasure; indepFun_const_left (fun _ : ℝ => (0 : ℝ)) (KF003.path N)

/-- NC-E01. Without `S_s > 0` the whole-path ordering says nothing about the spectra: densities 1 and 2, zero signal. -/
theorem ncE01_no_signal : ∃ (Ω₁ Ω₂ : Type) (_mΩ₁ : MeasurableSpace Ω₁) (_mΩ₂ : MeasurableSpace Ω₂) (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    (s₁ : ℝ → Ω₁ → ℝ) (s₂ : ℝ → Ω₂ → ℝ) (N₁ : Span → Ω₁ → ℝ) (N₂ : Span → Ω₂ → ℝ) (Ss : ℝ → ℝ),
    Model μ₁ s₁ N₁ Ss (fun _ => 1) ∧ Model μ₂ s₂ N₂ Ss (fun _ => 2) ∧
      PathLE (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂)) ∧ ¬ ∀ᵐ _ω : ℝ, (2 : ℝ) ≤ 1 := by
  obtain ⟨Ω₁, m₁, P₁, N₁, hP₁, h₁⟩ := exists_noise (admissible_const zero_le_one)
  obtain ⟨Ω₂, m₂, P₂, N₂, hP₂, h₂⟩ := exists_noise (admissible_const zero_le_two)
  refine ⟨Ω₁, Ω₂, m₁, m₂, P₁, P₂, fun _ _ => 0, fun _ _ => 0, N₁, N₂, fun _ => 0, model_zero h₁, model_zero h₂, ?_, ?_⟩
  · have e1 : obs (fun (_ : ℝ) (_ : Ω₁) => (0 : ℝ)) N₁ = N₁ := by funext I ω; simp [obs]
    have e2 : obs (fun (_ : ℝ) (_ : Ω₂) => (0 : ℝ)) N₂ = N₂ := by funext I ω; simp [obs]
    rw [e1, e2]
    have m1 : Measurable (KF003.path N₁) := Measurable.of_eval h₁.meas
    have m2 : Measurable (KF003.path N₂) := Measurable.of_eval h₂.meas
    refine ⟨Ω₂ × Ω₁, Span → ℝ, inferInstance, inferInstance, P₂.prod P₁, fun _ _ => 0, fun I z => N₂ I z.1, fun I z => N₁ I z.2,
      fun z => KF003.path N₁ z.2, inferInstance, ⟨measurable_const, m2.comp measurable_fst, m1.comp measurable_snd, m1.comp measurable_snd, ?_, le_sup_right⟩,
      ?_, ?_⟩
    · exact (indepFun_prod (X := fun ω => ((fun _ : ℝ => (0 : ℝ)), KF003.path N₂ ω)) (Y := KF003.path N₁) (measurable_const.prodMk m2) m1).symm
    · unfold jointLaw
      conv_rhs => rw [← (measurePreserving_fst (μ := P₂) (ν := P₁)).map_eq]
      exact (Measure.map_map (measurable_const.prodMk m2) measurable_fst).symm
    · unfold jointLaw
      conv_rhs => rw [← (measurePreserving_snd (μ := P₂) (ν := P₁)).map_eq]
      exact (Measure.map_map (measurable_const.prodMk m1) measurable_snd).symm
  · rw [eventually_const]
    norm_num

/-- NC-E02. Without independence of `U` every observation of a signal is "manufactured" from every other: white noises 1 and 2, positive
signal density, all other garbling conditions, and the spectral ordering fails. -/
theorem ncE02_dependent_noise : ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (s : ℝ → Ω → ℝ) (N₁ N₂ : Span → Ω → ℝ) (U : Ω → Span → ℝ),
    Model P s N₁ (ouDens 1 1) (fun _ => 1) ∧ Model P s N₂ (ouDens 1 1) (fun _ => 2) ∧ Measurable U ∧
      (∀ t, KF003.obsField (obs s N₁) (Iic t) ≤ KF003.obsField (obs s N₂) (Iic t) ⊔ KF003.sig U) ∧ ¬ ∀ᵐ _ω : ℝ, (2 : ℝ) ≤ 1 := by
  obtain ⟨Ω₀, m₀, P₀, s, hP₀, hs, -⟩ := exists_ou (lam := 1) (Sig := 1) one_pos zero_le_one
  obtain ⟨Ω₁, m₁, P₁, N₁, hP₁, h₁⟩ := exists_noise (admissible_const zero_le_one)
  obtain ⟨Ω₂, m₂, P₂, N₂, hP₂, h₂⟩ := exists_noise (admissible_const zero_le_two)
  have M := model_prod (P₂ := P₁.prod P₂) hs (h₁.comp (measurePreserving_fst (μ := P₁) (ν := P₂)))
  have M' := model_prod (P₂ := P₁.prod P₂) hs (h₂.comp (measurePreserving_snd (μ := P₁) (ν := P₂)))
  refine ⟨Ω₀ × Ω₁ × Ω₂, inferInstance, P₀.prod (P₁.prod P₂), _, _, _, KF003.path (obs (fun t z => s t z.1) fun I z => N₁ I z.2.1), M, M',
    Measurable.of_eval M.obs_measurable, fun t => ?_, ?_⟩
  · refine le_sup_of_le_right (iSup₂_le fun I _ => ?_)
    exact ((measurable_pi_apply I).comp (comap_measurable (KF003.path (obs (fun t (z : Ω₀ × Ω₁ × Ω₂) => s t z.1) fun I z => N₁ I z.2.1)))).comap_le
  · rw [eventually_const]
    norm_num

/-- A continuous inequality that holds almost everywhere holds everywhere. -/
theorem le_of_ae_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ᵐ ω, f ω ≤ g ω) (ω : ℝ) : f ω ≤ g ω := by
  have hd : Dense {ω | f ω ≤ g ω} := Measure.dense_of_ae h
  have hc : IsClosed {ω | f ω ≤ g ω} := isClosed_le hf hg
  have := hc.closure_eq ▸ hd.closure_eq
  exact (this ▸ mem_univ ω : ω ∈ {ω | f ω ≤ g ω})

theorem continuous_ouDens {lam : ℝ} (hl : 0 < lam) (Sig : ℝ) : Continuous (ouDens lam Sig) := by
  unfold ouDens
  exact continuous_const.div₀ (by fun_prop) fun ω => by positivity

/-- NC-E03. Equal one-time laws are too weak: two noises for which signal value and observation over one fixed interval have the same
joint law at every time, and yet the processes are not ordered. -/
theorem ncE03_one_time_laws : ∃ (Ω₁ Ω₂ : Type) (_mΩ₁ : MeasurableSpace Ω₁) (_mΩ₂ : MeasurableSpace Ω₂) (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    (s₁ : ℝ → Ω₁ → ℝ) (s₂ : ℝ → Ω₂ → ℝ) (N₁ : Span → Ω₁ → ℝ) (N₂ : Span → Ω₂ → ℝ) (S₁ S₂ : ℝ → ℝ),
    Model μ₁ s₁ N₁ (ouDens 1 1) S₁ ∧ Model μ₂ s₂ N₂ (ouDens 1 1) S₂ ∧
      (∀ t, μ₁.map (fun ω => (s₁ t ω, obs s₁ N₁ ⟨0, 1⟩ ω)) = μ₂.map (fun ω => (s₂ t ω, obs s₂ N₂ ⟨0, 1⟩ ω))) ∧
      ¬ CausalLE (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂)) := by
  have hou := ouDens_signal (lam := 1) (Sig := 1) one_pos zero_le_one
  set I₀ : Span := ⟨0, 1⟩
  set V := ∫ ω, spanCas I₀ ω * spanCas I₀ ω ∂spec (ouDens 1 1)
  -- the white density with the same variance over `[0, 1]`
  have hV0 : 0 ≤ V := integral_nonneg fun ω => mul_self_nonneg _
  have hw1 : ∫ ω, spanCas I₀ ω * spanCas I₀ ω ∂spec (fun _ => V) = V := by
    simp only [spanCas_eq]
    have ha := admissible_const hV0
    rw [integral_hartley ha.meas ha.nonneg ha.even (memLp_spanCos ha I₀) (memLp_spanCos ha I₀) (memLp_spanSin ha I₀) (memLp_spanSin ha I₀)
      (spanCos_neg I₀) (spanCos_neg I₀) (spanSin_neg I₀) (spanSin_neg I₀), white_cov hV0]
    simp only [I₀]
    norm_num
  have hVpos : 0 < V := by
    refine hV0.lt_of_ne fun h0 => ?_
    have hz := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg _)
      ((memLp_spanCas hou.admissible I₀).integrable_mul (memLp_spanCas hou.admissible I₀))).1 h0.symm
    have hz' := (ae_withDensity_iff (μ := volume) (f := fun ω => ENNReal.ofReal (ouDens 1 1 ω / (2 * Real.pi)))
      ((hou.meas.div_const _).ennreal_ofReal)).1 hz
    have hall : ∀ᵐ ω, spanCas I₀ ω * spanCas I₀ ω ≤ 0 := hz'.mono fun ω hω => by
      have hp : 0 < ouDens 1 1 ω / (2 * Real.pi) := div_pos (ouDens_pos one_pos one_pos ω) (by positivity)
      exact (hω (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hp)).le
    have hcont : Continuous (spanCas I₀) := by
      rw [show spanCas I₀ = fun ω => spanCos I₀ ω + spanSin I₀ ω from funext (spanCas_eq I₀)]
      exact (continuous_spanCos I₀).add (continuous_spanSin I₀)
    have := le_of_ae_le (hcont.mul hcont) continuous_const hall 0
    simp [spanCas, cas, I₀] at this
    linarith
  obtain ⟨Ω₁, m₁, μ₁, s₁, N₁, hP₁, M₁⟩ := exists_model (lam := 1) (Sig := 1) one_pos zero_le_one hou.admissible
  obtain ⟨Ω₂, m₂, μ₂, s₂, N₂, hP₂, M₂⟩ := exists_model (lam := 1) (Sig := 1) one_pos zero_le_one (admissible_const hV0)
  refine ⟨Ω₁, Ω₂, m₁, m₂, μ₁, μ₂, s₁, s₂, N₁, N₂, ouDens 1 1, fun _ => V, M₁, M₂, fun t => ?_, fun hle => ?_⟩
  · set e : Fin 2 → ℝ ⊕ Span := ![Sum.inl t, Sum.inr I₀]
    have key := gaussian_law_eq ((gaussian_of_near M₁.gaussian M₁.mean M₁.near_joint).comp_right e)
      ((gaussian_of_near M₂.gaussian M₂.mean M₂.near_joint).comp_right e)
      (fun i => (M₁.near_joint (e i)).integral_eq_zero M₁.gaussian M₁.mean) (fun i => (M₂.near_joint (e i)).integral_eq_zero M₂.gaussian M₂.mean)
      (fun i => M₁.measurable_joint (e i)) (fun i => M₂.measurable_joint (e i)) fun i j => by
        simp only [Function.comp_apply]
        rw [M₁.joint_cov, M₂.joint_cov]
        congr 1
        fin_cases i <;> fin_cases j <;> simp [e, V, hw1]
    have hψ : Measurable fun f : Fin 2 → ℝ => (f 0, f 1) := by fun_prop
    have := congrArg (Measure.map fun f : Fin 2 → ℝ => (f 0, f 1)) key
    have e1 := Measure.map_map (μ := μ₁) hψ (Measurable.of_eval fun i => M₁.measurable_joint (e i))
    have e2 := Measure.map_map (μ := μ₂) hψ (Measurable.of_eval fun i => M₂.measurable_joint (e i))
    exact e1.symm.trans (this.trans e2)
  · have hdom : ∀ᵐ ω : ℝ, V ≤ ouDens 1 1 ω :=
      ((theorem_7_6 M₁ M₂ (Eventually.of_forall (ouDens_pos one_pos one_pos))).out 1 2).1 hle
    have hall := le_of_ae_le continuous_const (continuous_ouDens one_pos 1) hdom
    have h1 := hall (1 + 2 / V)
    rw [ouDens, le_div_iff₀ (by positivity)] at h1
    have h2 : V * (2 / V) = 2 := by field_simp
    have h3 : 0 < 2 / V := by positivity
    nlinarith [mul_pos hVpos h3]

/-- NC-E04. Crossing spectra. The matched-variance pair `2vτ/(1 + τ²ω²)`, `τ₁ < τ₂`, is ordered at `ω = 0` and has equal total power;
neither observation is a garbling of the other, causal or not. -/
theorem ncE04_crossing {v a b : ℝ} (hv : 0 < v) (ha : 0 < a) (hab : a < b) {Ω₁ Ω₂ : Type} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {s₁ : ℝ → Ω₁ → ℝ} {s₂ : ℝ → Ω₂ → ℝ} {N₁ : Span → Ω₁ → ℝ} {N₂ : Span → Ω₂ → ℝ} {Ss : ℝ → ℝ}
    (h₁ : Model μ₁ s₁ N₁ Ss fun ω => 2 * v * a / (1 + a ^ 2 * ω ^ 2)) (h₂ : Model μ₂ s₂ N₂ Ss fun ω => 2 * v * b / (1 + b ^ 2 * ω ^ 2))
    (hpos : ∀ᵐ ω, 0 < Ss ω) :
    ¬ PathLE (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂)) ∧ ¬ PathLE (jointLaw μ₂ s₂ (obs s₂ N₂)) (jointLaw μ₁ s₁ (obs s₁ N₁)) := by
  have hb : 0 < b := ha.trans hab
  have hc : ∀ τ : ℝ, Continuous fun ω : ℝ => 2 * v * τ / (1 + τ ^ 2 * ω ^ 2) := fun τ =>
    continuous_const.div₀ (by fun_prop) fun ω => by positivity
  constructor
  · intro h
    have := le_of_ae_le (hc b) (hc a) (dominates_of_path h₁ h₂ hpos h) 0
    norm_num at this
    nlinarith
  · intro h
    have := le_of_ae_le (hc a) (hc b) (dominates_of_path h₂ h₁ hpos h) (2 / a)
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at this
    have e1 : a ^ 2 * (2 / a) ^ 2 = 4 := by field_simp; norm_num
    have e2 : a ^ 2 * (b ^ 2 * (2 / a) ^ 2) = 4 * b ^ 2 := by field_simp; ring
    rw [e1] at this
    have h1 : a * (1 + b ^ 2 * (2 / a) ^ 2) ≤ b * 5 := by nlinarith
    have h2 : a ^ 2 * (1 + b ^ 2 * (2 / a) ^ 2) ≤ a * (b * 5) := by nlinarith
    rw [mul_add, e2] at h2
    nlinarith [mul_pos (sub_pos.2 hab) hb]

/-- NC-E05. An altered error density: with `S_s + 2S` in the denominator the smoothing error of `s(0)` comes out wrong, for every
Ornstein-Uhlenbeck signal and every white noise. -/
theorem ncE05_altered_density {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {s : ℝ → Ω → ℝ} {N : Span → Ω → ℝ} {lam Sig c : ℝ}
    (hl : 0 < lam) (hS : 0 < Sig) (hc : 0 < c) (h : Model μ s N (ouDens lam Sig) fun _ => c) :
    KF003.mse μ (KF003.sig (KF003.path (obs s N))) (s 0)
      ≠ ∫ _ω, 1 ∂spec (fun ω => ouDens lam Sig ω * c / (ouDens lam Sig ω + 2 * c)) := by
  have hd := h.signal.dens
  have hh := hdens_signal hd h.noise.dens
  have hp := ouDens_pos hl hS
  set g : ℝ → ℝ := fun ω => ouDens lam Sig ω * c / (ouDens lam Sig ω + 2 * c)
  have hgm : Measurable g := (hd.meas.mul_const c).div (hd.meas.add_const _)
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => by have := hp ω; positivity
  have hlt : ∀ ω, g ω < hdens (ouDens lam Sig) (fun _ => c) ω := fun ω => by
    have := hp ω
    exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  have hgi : Integrable g := hh.integrable.mono' hgm.aestronglyMeasurable (Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (hg0 ω)]; exact (hlt ω).le)
  have e := h.mse_eq (h.signal.sym_self 0)
  have e1 : ∀ ω, cas 0 ω ^ 2 = 1 := fun ω => by simp [cas]
  simp only [e1] at e
  rw [e, integral_spec hh.meas hh.nonneg, integral_spec hgm hg0]
  simp only [mul_one]
  rw [integral_div, integral_div]
  intro heq
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have heq' := (div_left_inj₀ hπ).1 heq
  have hz : ∫ ω, (hdens (ouDens lam Sig) (fun _ => c) ω - g ω) = 0 := by rw [integral_sub hh.integrable hgi, heq', sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => (sub_pos.2 (hlt ω)).le) (hh.integrable.sub hgi)).1 hz
  obtain ⟨ω, hω⟩ := hae.exists
  exact (sub_pos.2 (hlt ω)).ne' hω

/-- NC-E06. For `S_s = 0` the map `x ↦ S_s x/(S_s + x)` is constant. -/
theorem ncE06_flat_map : ¬ ∀ x y : ℝ, 0 ≤ x → x < y → (0 : ℝ) * x / (0 + x) < 0 * y / (0 + y) := fun h => by
  have := h 0 1 le_rfl one_pos
  simp at this

/-- NC-E07. A negative "density" is the density of no noise: the variance over `[0, 1]` would be negative. -/
theorem ncE07_negative_density {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    ∫ ω, X ω ^ 2 ∂P ≠ ∫ ω, (-1 : ℝ) / (2 * Real.pi) * (spanCos ⟨0, 1⟩ ω ^ 2 + spanSin ⟨0, 1⟩ ω ^ 2) := by
  have h := white_cov zero_le_one ⟨0, 1⟩ ⟨0, 1⟩
  rw [integral_spec measurable_const fun _ => zero_le_one] at h
  norm_num at h
  have e : ∫ ω, (-1 : ℝ) / (2 * Real.pi) * (spanCos ⟨0, 1⟩ ω ^ 2 + spanSin ⟨0, 1⟩ ω ^ 2) = -1 := by
    rw [← neg_eq_iff_eq_neg, ← integral_neg]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_)) h
    simp only [pow_two]
    field_simp
  rw [e]
  have : 0 ≤ ∫ ω, X ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  linarith

/-- Positive control. Theorem 7.6 has strict instances: white noises of densities 2 and 1 over an Ornstein-Uhlenbeck signal are ordered in
one direction only. -/
theorem pcE_strict : ∃ (Ω₁ Ω₂ : Type) (_mΩ₁ : MeasurableSpace Ω₁) (_mΩ₂ : MeasurableSpace Ω₂) (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    (s₁ : ℝ → Ω₁ → ℝ) (s₂ : ℝ → Ω₂ → ℝ) (N₁ : Span → Ω₁ → ℝ) (N₂ : Span → Ω₂ → ℝ),
    Model μ₁ s₁ N₁ (ouDens 1 1) (fun _ => 2) ∧ Model μ₂ s₂ N₂ (ouDens 1 1) (fun _ => 1) ∧
      CausalLE (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂)) ∧
      ¬ PathLE (jointLaw μ₂ s₂ (obs s₂ N₂)) (jointLaw μ₁ s₁ (obs s₁ N₁)) := by
  obtain ⟨Ω₁, m₁, μ₁, s₁, N₁, hP₁, M₁⟩ := exists_model (lam := 1) (Sig := 1) one_pos zero_le_one (admissible_const zero_le_two)
  obtain ⟨Ω₂, m₂, μ₂, s₂, N₂, hP₂, M₂⟩ := exists_model (lam := 1) (Sig := 1) one_pos zero_le_one (admissible_const zero_le_one)
  have hpos : ∀ᵐ ω : ℝ, 0 < ouDens 1 1 ω := Eventually.of_forall (ouDens_pos one_pos one_pos)
  refine ⟨Ω₁, Ω₂, m₁, m₂, μ₁, μ₂, s₁, s₂, N₁, N₂, M₁, M₂, ?_, fun h => ?_⟩
  · exact AdditiveLE.causal ⟨_, additive_of_dominates M₁ M₂ (Eventually.of_forall fun _ => one_le_two)⟩
  · have := dominates_of_path M₂ M₁ hpos h
    rw [eventually_const] at this
    norm_num at this

end RLT.KF004
