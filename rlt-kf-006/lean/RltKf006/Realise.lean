/-
RLT-KF-006, part 5: a construction. A coin, tossed once and shown to the observer, decides between a full and a poorer observation.
Its error is exact, and it realises every non-increasing curve as the error of a causally ordered sweep.
-/
import RltKf006.Phase

namespace RLT.KF006

open MeasureTheory ProbabilityTheory Set Filter Topology

/-- A coin that shows `true` with probability `q`. -/
noncomputable def coin (q : ℝ) : Measure Bool :=
  ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false

theorem coin_prob {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : IsProbabilityMeasure (coin q) := ⟨by
  rw [coin, add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add h0 (by linarith)]
  simp⟩

section Coin
variable {S : Type*} [iS : MeasurableSpace S] {ρ : Measure S} [hρ : IsProbabilityMeasure ρ]

theorem prod_coin (q : ℝ) : ρ.prod (coin q) = ENNReal.ofReal q • ρ.map (fun s => (s, true)) + ENNReal.ofReal (1 - q) • ρ.map (fun s => (s, false)) := by
  rw [coin, Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right, Measure.prod_dirac, Measure.prod_dirac]

theorem integral_coin {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {f : S × Bool → ℝ} (hf : Integrable f (ρ.prod (coin q))) :
    ∫ p, f p ∂ρ.prod (coin q) = q * ∫ s, f (s, true) ∂ρ + (1 - q) * ∫ s, f (s, false) ∂ρ := by
  rw [prod_coin] at hf ⊢
  rw [integral_add_measure hf.left_of_add_measure hf.right_of_add_measure, integral_smul_measure, integral_smul_measure,
    (measurableEmbedding_prod_mk_right true).integral_map, (measurableEmbedding_prod_mk_right false).integral_map,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]

/-- Two coins, both `true`: a coin with the product probability. -/
theorem coin_and {q k : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    ((ρ.prod (coin q)).prod (coin k)).map (fun w => (w.1.1, w.1.2 && w.2)) = ρ.prod (coin (q * k)) := by
  have hc := coin_prob hq0 hq1
  have m1 : Measurable fun w : (S × Bool) × Bool => (w.1.1, w.1.2 && w.2) := by
    refine (measurable_fst.comp measurable_fst).prodMk ?_
    exact (Measurable.of_discrete (f := fun b : Bool × Bool => b.1 && b.2)).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  rw [prod_coin (ρ := ρ.prod (coin q)) k, prod_coin (ρ := ρ) q, prod_coin (ρ := ρ) (q * k), Measure.map_add _ _ m1, Measure.map_smul _ m1.aemeasurable,
    Measure.map_smul _ m1.aemeasurable, Measure.map_map m1 (by fun_prop), Measure.map_map m1 (by fun_prop)]
  have m2 : Measurable ((fun w : (S × Bool) × Bool => (w.1.1, w.1.2 && w.2)) ∘ fun p => (p, true)) := m1.comp (by fun_prop)
  have m3 : Measurable ((fun w : (S × Bool) × Bool => (w.1.1, w.1.2 && w.2)) ∘ fun p => (p, false)) := m1.comp (by fun_prop)
  rw [Measure.map_add _ _ m2, Measure.map_add _ _ m3, Measure.map_smul _ m2.aemeasurable, Measure.map_smul _ m2.aemeasurable,
    Measure.map_smul _ m3.aemeasurable, Measure.map_smul _ m3.aemeasurable, Measure.map_map m2 (by fun_prop), Measure.map_map m2 (by fun_prop),
    Measure.map_map m3 (by fun_prop), Measure.map_map m3 (by fun_prop)]
  simp only [Function.comp_def, Bool.and_true, Bool.and_false, smul_add, smul_smul]
  rw [add_assoc, ← add_smul, ← add_smul]
  have w1 : ENNReal.ofReal k * ENNReal.ofReal q = ENNReal.ofReal (q * k) := by rw [← ENNReal.ofReal_mul hk0, mul_comm]
  have w2 : ENNReal.ofReal k * ENNReal.ofReal (1 - q) + (ENNReal.ofReal (1 - k) * ENNReal.ofReal q + ENNReal.ofReal (1 - k) * ENNReal.ofReal (1 - q))
      = ENNReal.ofReal (1 - q * k) := by
    have a1 : 0 ≤ 1 - k := by linarith
    have a2 : 0 ≤ 1 - q := by linarith
    rw [← ENNReal.ofReal_mul hk0, ← ENNReal.ofReal_mul a1, ← ENNReal.ofReal_mul a1, ← ENNReal.ofReal_add (mul_nonneg a1 hq0) (mul_nonneg a1 a2),
      ← ENNReal.ofReal_add (mul_nonneg hk0 a2) (add_nonneg (mul_nonneg a1 hq0) (mul_nonneg a1 a2))]
    congr 1
    ring
  rw [w1, w2]

end Coin

/-- When the residual of an `m`-measurable estimator is orthogonal to every `m`-measurable square-integrable function, that estimator
gives the error. -/
theorem mse_of_orthogonal {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} [hμ : IsProbabilityMeasure μ] (hm : m ≤ m0) {Z W : Ω → ℝ}
    (hZ : MemLp Z 2 μ) (hW : MemLp W 2 μ) (hWm : StronglyMeasurable[m] W)
    (h : ∀ V : Ω → ℝ, MemLp V 2 μ → StronglyMeasurable[m] V → ∫ ω, (Z ω - W ω) * V ω ∂μ = 0) :
    KF003.mse μ m Z = ∫ ω, (Z ω - W ω) ^ 2 ∂μ := by
  have hc : MemLp (μ[Z|m]) 2 μ := hZ.condExp (by norm_num)
  have hV := hc.sub hW
  have hVm : StronglyMeasurable[m] (μ[Z|m] - W) := stronglyMeasurable_condExp.sub hWm
  have h1 := h _ hV hVm
  have h2 := KF003.residual_orthogonal hm hZ hV hVm
  have h3 : ∫ ω, ((μ[Z|m]) ω - W ω) ^ 2 ∂μ = 0 := by
    have := integral_sub ((hZ.sub hW).integrable_mul hV) ((hZ.sub hc).integrable_mul hV)
    simp only [Pi.mul_apply, Pi.sub_apply] at this h1 h2
    rw [h1, h2, sub_zero] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
  rw [KF003.mse_pythagoras hm hZ hW hWm, h3, add_zero]

/-- The error when the σ-field is independent of the target. -/
theorem mse_of_indep {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} [hμ : IsProbabilityMeasure μ] (hm : m ≤ m0) {Z : Ω → ℝ} (hZ : Measurable Z)
    (hi : Indep (KF003.sig Z) m μ) : KF003.mse μ m Z = ∫ ω, (Z ω - ∫ ω', Z ω' ∂μ) ^ 2 ∂μ := by
  have e : μ[Z|m] =ᵐ[μ] fun _ => ∫ ω, Z ω ∂μ := condExp_indep_eq hZ.comap_le hm (comap_measurable Z).stronglyMeasurable hi
  exact integral_congr_ae (e.mono fun ω hω => by simp only [hω])

/-- The error when the target is observed. -/
theorem mse_of_known {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} [hμ : IsProbabilityMeasure μ] (hm : m ≤ m0) {Z : Ω → ℝ} (hZ : MemLp Z 2 μ)
    (hZm : StronglyMeasurable[m] Z) : KF003.mse μ m Z = 0 := by
  have h := KF003.mse_le_of_measurable hm hZ hZ hZm
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero] at h
  exact le_antisymm h (integral_nonneg fun _ => sq_nonneg _)

section Switch
variable {S J O : Type} [iS : MeasurableSpace S] [iO : MeasurableSpace O] {ρ : Measure S} [hρ : IsProbabilityMeasure ρ]

/-- The switched observation: the coin, and the observation `a` or `r` according to it. -/
def switch (a r : J → S → O) (j : J) (w : S × Bool) : Bool × O :=
  (w.2, if w.2 then a j w.1 else r j w.1)

theorem switch_measurable {a r : J → S → O} (ha : ∀ j, Measurable (a j)) (hr : ∀ j, Measurable (r j)) (j : J) : Measurable (switch a r j) :=
  measurable_snd.prodMk (Measurable.ite (measurable_snd (measurableSet_singleton true)) ((ha j).comp measurable_fst) ((hr j).comp measurable_fst))

/-- The error of the switched observation: zero when the target is seen, its variance when the poorer observation is independent of it. -/
theorem switch_mse {a r : J → S → O} (ha : ∀ j, Measurable (a j)) (hr : ∀ j, Measurable (r j)) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {A : Set J} {j₀ : J}
    (hj : j₀ ∈ A) {φ : O → ℝ} (hφ : Measurable φ) (hz : MemLp (fun s => φ (a j₀ s)) 2 ρ)
    (hi : IndepFun (fun s => φ (a j₀ s)) (fun s => A.domRestrict (KF003.path r s)) ρ) :
    KF003.mse (ρ.prod (coin q)) (KF003.obsField (switch a r) A) (fun w => φ (a j₀ w.1))
      = (1 - q) * ∫ s, (φ (a j₀ s) - ∫ s', φ (a j₀ s') ∂ρ) ^ 2 ∂ρ := by
  have hc := coin_prob h0 h1
  set c := ∫ s', φ (a j₀ s') ∂ρ
  have hY := switch_measurable ha hr
  have hm : KF003.obsField (switch a r) A ≤ Prod.instMeasurableSpace := iSup₂_le fun j _ => (hY j).comap_le
  have hZ : MemLp (fun w : S × Bool => φ (a j₀ w.1)) 2 (ρ.prod (coin q)) := hz.comp_measurePreserving measurePreserving_fst
  -- the estimator: the target when it is seen, its mean otherwise
  set g : Bool × O → ℝ := fun b => if b.1 then φ b.2 else c
  have hg : Measurable g := Measurable.ite (measurable_fst (measurableSet_singleton true)) (hφ.comp measurable_snd) measurable_const
  set W : S × Bool → ℝ := fun w => g (switch a r j₀ w)
  have hWT : ∀ s, W (s, true) = φ (a j₀ s) := fun s => by simp [W, g, switch]
  have hWF : ∀ s, W (s, false) = c := fun s => by simp [W, g, switch]
  have hWs : StronglyMeasurable[KF003.obsField (switch a r) A] W := by
    refine Measurable.stronglyMeasurable (hg.comp ?_)
    exact measurable_iff_comap_le.2 (le_iSup₂_of_le j₀ hj le_rfl)
  have hW : MemLp W 2 (ρ.prod (coin q)) := by
    refine (hZ.norm.add (memLp_const |c|)).mono' (hg.comp (hY j₀)).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    obtain ⟨s, b⟩ := w
    cases b
    · rw [hWF]; exact le_add_of_nonneg_left (norm_nonneg (φ (a j₀ s)))
    · rw [hWT]; exact le_add_of_nonneg_right (abs_nonneg _)
  have hsq := integral_coin h0 h1 (hZ.sub hW).integrable_sq
  simp only [Pi.sub_apply] at hsq
  rw [mse_of_orthogonal hm hZ hW hWs fun V hV hVs => ?_, hsq]
  · simp only [hWT, hWF, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, mul_zero, zero_add]
  · have hop := integral_coin h0 h1 ((hZ.sub hW).integrable_mul hV)
    simp only [Pi.mul_apply, Pi.sub_apply] at hop
    rw [hop]
    simp only [hWT, hWF, sub_self, zero_mul, integral_zero, mul_zero, zero_add]
    -- when the target is unseen, `V` is a function of the poorer observation
    have hVm := hVs.measurable
    rw [← KF003.sig_restrict] at hVm
    obtain ⟨G, hG, e⟩ := hVm.exists_eq_measurable_comp
    set H : (A → O) → ℝ := fun f => G fun j => (false, f j)
    have hH : Measurable H := hG.comp (Measurable.of_eval fun j => measurable_const.prodMk (measurable_pi_apply j))
    have e' : ∀ s, V (s, false) = H (A.domRestrict (KF003.path r s)) := fun s => by
      rw [e]
      rfl
    have hrm := measurable_restrict_path hr A
    have hz1 : Measurable fun s => φ (a j₀ s) := hφ.comp (ha j₀)
    have h2 := (hi.comp (measurable_id.sub_const c) hH).integral_fun_mul_eq_mul_integral (hz1.sub_const c).aestronglyMeasurable (hH.comp hrm).aestronglyMeasurable
    simp only [Function.comp_apply, id] at h2
    have h3 : ∫ s, (φ (a j₀ s) - c) ∂ρ = 0 := by
      rw [integral_sub (hz.integrable one_le_two) (integrable_const _)]
      simp [c]
    simp only [e']
    rw [h2, h3, zero_mul, mul_zero]

/-- With a constant in place of the poorer observation, less probability of seeing is a causal garbling. -/
theorem switch_causal [iJ : Preorder J] {a : J → S → O} (ha : ∀ j, Measurable (a j)) (o : O) {q₁ q₂ : ℝ} (h0 : 0 ≤ q₁) (h : q₁ ≤ q₂) (h1 : q₂ ≤ 1) :
    CausalLE ((ρ.prod (coin q₁)).map fun w => (w.1, KF003.path (switch a fun _ _ => o) w))
      ((ρ.prod (coin q₂)).map fun w => (w.1, KF003.path (switch a fun _ _ => o) w)) := by
  have h2 : 0 ≤ q₂ := h0.trans h
  have hk0 : 0 ≤ q₁ / q₂ := div_nonneg h0 h2
  have hk1 : q₁ / q₂ ≤ 1 := div_le_one_of_le₀ h h2
  have hqk : q₂ * (q₁ / q₂) = q₁ := by
    rcases h2.eq_or_lt with h' | h'
    · rw [← h', zero_mul]; exact (le_antisymm (h.trans h'.symm.le) h0).symm
    · field_simp
  have hc := coin_prob h2 h1
  have hc' := coin_prob hk0 hk1
  set Y : J → S × Bool → Bool × O := switch a fun _ _ => o
  have hY : ∀ j, Measurable (Y j) := switch_measurable ha fun _ => measurable_const
  -- a second coin hides the observation
  set thin : (Bool × O) × Bool → Bool × O := fun b => if b.2 then b.1 else (false, o)
  have ht : Measurable thin := Measurable.ite (measurable_snd (measurableSet_singleton true)) measurable_fst measurable_const
  have hY₂ : ∀ j, Measurable fun w : (S × Bool) × Bool => Y j w.1 := fun j => (hY j).comp measurable_fst
  refine ⟨(S × Bool) × Bool, Bool, inferInstance, inferInstance, (ρ.prod (coin q₂)).prod (coin (q₁ / q₂)), fun w => w.1.1, fun j w => Y j w.1,
    fun j w => thin (Y j w.1, w.2), Prod.snd, inferInstance, ⟨measurable_fst.comp measurable_fst, hY₂, measurable_snd,
      fun j => ht.comp ((hY₂ j).prodMk measurable_snd), ?_, fun t => ?_⟩, ?_, ?_⟩
  · exact (indepFun_prod (μ := ρ.prod (coin q₂)) (ν := coin (q₁ / q₂)) (X := fun w => (w.1, KF003.path Y w)) (Y := id)
      (measurable_fst.prodMk (KF003.measurable_path hY)) measurable_id).symm
  · refine iSup₂_le fun j hj => ?_
    have m1 : Measurable[KF003.obsField (fun j (w : (S × Bool) × Bool) => Y j w.1) (Iic t) ⊔ KF003.sig (Prod.snd : (S × Bool) × Bool → Bool)]
        fun w : (S × Bool) × Bool => (Y j w.1, w.2) :=
      Measurable.prodMk (measurable_iff_comap_le.2 (le_sup_of_le_left (le_iSup₂_of_le j hj le_rfl))) (measurable_iff_comap_le.2 le_sup_right)
    exact measurable_iff_comap_le.1 (ht.comp m1)
  · have hm : Measurable fun w : S × Bool => (w.1, KF003.path Y w) := measurable_fst.prodMk (KF003.measurable_path hY)
    have := (measurePreserving_fst (μ := ρ.prod (coin q₂)) (ν := coin (q₁ / q₂))).map_eq
    conv_rhs => rw [← this]
    rw [Measure.map_map hm measurable_fst]
    rfl
  · have hm : Measurable fun w : S × Bool => (w.1, KF003.path Y w) := measurable_fst.prodMk (KF003.measurable_path hY)
    have m1 : Measurable fun w : (S × Bool) × Bool => (w.1.1, w.1.2 && w.2) :=
      (measurable_fst.comp measurable_fst).prodMk ((Measurable.of_discrete (f := fun b : Bool × Bool => b.1 && b.2)).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have e := coin_and (ρ := ρ) h2 h1 hk0 hk1
    rw [hqk] at e
    rw [← e, Measure.map_map hm m1]
    congr 1
    funext w
    obtain ⟨⟨s, b⟩, u⟩ := w
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    funext j
    cases b <;> cases u <;> simp [KF003.path, thin, Y, switch]

end Switch

/-- KJ-O6. **Realisation.** For any signal with finite second moments and any non-increasing `p` with values in `[0, 1]` there is a causally
ordered sweep of observations of that signal whose error is `p θ` times the variance of the signal, at every time. When the signal is
stationary, signal and observation are jointly stationary. -/
theorem realisation (ρ : Measure (ℝ → ℝ)) [hρ : IsProbabilityMeasure ρ] (hZ : ∀ t, MemLp (fun x : ℝ → ℝ => x t) 2 ρ) {ι : Type*} [hι : LinearOrder ι]
    {D : Set ι} {p : ι → ℝ} (hp : AntitoneOn p D) (h01 : ∀ θ ∈ D, 0 ≤ p θ ∧ p θ ≤ 1) :
    ∃ L : ι → Measure ((ℝ → ℝ) × (ℝ → Bool × ℝ)),
      (∀ θ ∈ D, IsProbabilityMeasure (L θ) ∧ (L θ).map Prod.fst = ρ ∧
        ((∀ τ, ρ.map (fun x u => x (u + τ)) = ρ) → ∀ τ, Cyclostationary (L θ) (fun t => Iic t) τ)) ∧
      (∀ θ₁ ∈ D, ∀ θ₂ ∈ D, θ₁ < θ₂ → CausalLE (L θ₁) (L θ₂)) ∧
      ∀ θ ∈ D, ∀ t, phaseErr (L θ) (fun t => Iic t) t = p θ * ∫ x, (x t - ∫ y, y t ∂ρ) ^ 2 ∂ρ := by
  set a : ℝ → (ℝ → ℝ) → ℝ := fun t x => x t
  have ha : ∀ t, Measurable (a t) := fun t => measurable_pi_apply t
  set Y : ℝ → (ℝ → ℝ) × Bool → Bool × ℝ := switch a fun _ _ => 0
  have hY : ∀ j, Measurable (Y j) := switch_measurable ha fun _ => measurable_const
  have hm : Measurable fun w : (ℝ → ℝ) × Bool => (w.1, KF003.path Y w) := measurable_fst.prodMk (KF003.measurable_path hY)
  refine ⟨fun θ => (ρ.prod (coin (1 - p θ))).map fun w => (w.1, KF003.path Y w), fun θ hθ => ?_, fun θ₁ h₁ θ₂ h₂ hlt => ?_, fun θ hθ t => ?_⟩
  · have hc := coin_prob (q := 1 - p θ) (by linarith [(h01 θ hθ).2]) (by linarith [(h01 θ hθ).1])
    refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_, fun hs τ => ⟨fun u => u + τ, fun t => by simp, ?_⟩⟩
    · rw [Measure.map_map measurable_fst hm]
      exact (measurePreserving_fst (μ := ρ) (ν := coin (1 - p θ))).map_eq
    · have hshift : Measurable fun (x : ℝ → ℝ) (u : ℝ) => x (u + τ) := Measurable.of_eval fun u => measurable_pi_apply _
      have hφ : Measurable fun q : (ℝ → ℝ) × (ℝ → Bool × ℝ) => ((fun u => q.1 (u + τ)), fun j => q.2 (j + τ)) :=
        (Measurable.of_eval fun u => (measurable_pi_apply _).comp measurable_fst).prodMk (Measurable.of_eval fun u => (measurable_pi_apply _).comp measurable_snd)
      have hmp := (⟨hshift, hs τ⟩ : MeasurePreserving _ ρ ρ).prod (MeasurePreserving.id (coin (1 - p θ)))
      have e := congrArg (Measure.map fun w => (w.1, KF003.path Y w)) hmp.map_eq
      rw [Measure.map_map hm hmp.measurable] at e
      refine Eq.trans ?_ e
      rw [Measure.map_map hφ hm]
      rfl
  · exact switch_causal ha 0 (by linarith [(h01 θ₁ h₁).2]) (by linarith [hp h₁ h₂ hlt.le]) (by linarith [(h01 θ₂ h₂).1])
  · have h0 : 0 ≤ 1 - p θ := by linarith [(h01 θ hθ).2]
    have h1 : 1 - p θ ≤ 1 := by linarith [(h01 θ hθ).1]
    have hc := coin_prob h0 h1
    have h2 := err_of_process (μ := ρ.prod (coin (1 - p θ))) (s := Prod.fst) (Y := Y) (z := fun x : ℝ → ℝ => x t) measurable_fst hY (measurable_pi_apply t)
      ((hZ t).comp_measurePreserving measurePreserving_fst) (Iic t)
    have h3 := switch_mse (ρ := ρ) (a := a) (r := fun _ _ => 0) ha (fun _ => measurable_const) h0 h1 (A := Iic t) (j₀ := t) self_mem_Iic (φ := id) measurable_id
      (hZ t) (indepFun_const_right _ (fun _ : Iic t => (0 : ℝ)))
    rw [sub_sub_cancel] at h3
    exact h2.trans h3

end RLT.KF006
