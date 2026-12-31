/-
RLT-KF-006, part 1: failure sets of non-increasing and non-decreasing error curves on an interval with or without its ends
(questions 1 and 2 of the author's reading of Corollary 7.3). Pure order and topology; the condition H2′ enters nowhere.
-/
import RltKf006.Defs

namespace RLT.KF006

open Set Filter Topology

section Order
variable {ι : Type*} [hι : LinearOrder ι] {D : Set ι} {P : ι → ℝ}

/-- KJ-S1. The failure set of a non-increasing curve is an initial segment of the domain. -/
theorem initial_segment (hP : AntitoneOn P D) (R : ℝ) {θ η : ι} (hθ : θ ∈ failureSet D P R) (hη : η ∈ D) (h : η ≤ θ) :
    η ∈ failureSet D P R :=
  ⟨hη, hθ.2.trans_le (hP hη hθ.1 h)⟩

/-- KJ-S2. The class, from monotonicity alone: continuity and H2′ are not assumed. -/
theorem class_of_antitone (hP : AntitoneOn P D) (R : ℝ) : LowerClass D (failureSet D P R) := by
  refine ⟨?_, ?_⟩
  · rcases (failureSet D P R).eq_empty_or_nonempty with h | ⟨c, hc⟩
    · exact .inl h
    by_cases hD : ∀ θ ∈ D, θ ∈ failureSet D P R
    · exact .inr (.inl (Subset.antisymm (fun θ h => h.1) hD))
    push Not at hD
    obtain ⟨v, hv, hvF⟩ := hD
    refine .inr (.inr ⟨⟨c, hc, fun θ hθ h => initial_segment hP R hc hθ h⟩, ?_⟩)
    rintro ⟨d, hd, hd'⟩
    rcases le_total v d with h | h
    · exact hvF (initial_segment hP R hd hv h)
    · exact hvF (hd' v hv h)
  · rintro ⟨θ, hθ, ⟨u, hu, huF, h⟩, -⟩
    exact huF (initial_segment hP R hθ hu h.le)

/-- KJ-S2 for the reverse ordering. -/
theorem class_of_monotone (hP : MonotoneOn P D) (R : ℝ) : UpperClass D (failureSet D P R) :=
  class_of_antitone (ι := ιᵒᵈ) (D := D) (P := P) (fun _ hx _ hy h => hP hy hx h) R |>.imp id fun h ⟨θ, hθ, hu, hv⟩ => h ⟨θ, hθ, hv, hu⟩

end Order

section Real
variable {D : Set ℝ} {P : ℝ → ℝ}

/-- KJ-S3. A continuous non-increasing curve on an interval, H2′ not assumed: the failure set is empty, the domain, or the part of the
domain below `x`, where `x` is the first point outside it and `P x = R`. -/
theorem trichotomy_lower (hD : D.OrdConnected) (hP : AntitoneOn P D) (hc : ContinuousOn P D) (R : ℝ) :
    failureSet D P R = ∅ ∨ failureSet D P R = D ∨
      ∃ x ∈ D, failureSet D P R = D ∩ Iio x ∧ P x = R ∧ IsLeast (D \ failureSet D P R) x ∧ (D ∩ Iio x).Nonempty := by
  rcases (failureSet D P R).eq_empty_or_nonempty with h | ⟨c, hcF⟩
  · exact .inl h
  by_cases hA : ∀ θ ∈ D, θ ∈ failureSet D P R
  · exact .inr (.inl (Subset.antisymm (fun θ h => h.1) hA))
  push Not at hA
  obtain ⟨v, hv, hvF⟩ := hA
  have hcv : c ≤ v := le_of_not_ge fun h => hvF (initial_segment hP R hcF hv h)
  have hsub : Icc c v ⊆ D := hD.out hcF.1 hv
  -- the level `R` is attained between `c` and `v`; take the first point where it is
  have hPv : P v ≤ R := not_lt.1 fun h => hvF ⟨hv, h⟩
  set E : Set ℝ := Icc c v ∩ P ⁻¹' Iic R
  have hE : IsClosed E := (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hne : E.Nonempty := ⟨v, ⟨hcv, le_rfl⟩, hPv⟩
  have hbd : BddBelow E := ⟨c, fun θ h => h.1.1⟩
  set x := sInf E
  have hx : x ∈ E := hE.csInf_mem hne hbd
  have hxD : x ∈ D := hsub hx.1
  have hxF : x ∉ failureSet D P R := fun h => absurd h.2 (not_lt.2 hx.2)
  have hcx : c < x := lt_of_le_of_ne hx.1.1 fun h => hxF (h ▸ hcF)
  have hbelow : ∀ θ ∈ D, θ < x → θ ∈ failureSet D P R := fun θ hθ h => by
    rcases le_total θ c with h' | h'
    · exact initial_segment hP R hcF hθ h'
    · by_contra hcon
      exact absurd (csInf_le hbd ⟨⟨h', h.le.trans hx.1.2⟩, not_lt.1 fun h'' => hcon ⟨hθ, h''⟩⟩) (not_le.2 h)
  have habove : ∀ θ ∈ failureSet D P R, θ < x := fun θ hθ => not_le.1 fun h => hxF (initial_segment hP R hθ hxD h)
  refine .inr (.inr ⟨x, hxD, Subset.antisymm (fun θ h => ⟨h.1, habove θ h⟩) (fun θ h => hbelow θ h.1 h.2), ?_, ⟨⟨hxD, hxF⟩, ?_⟩, ⟨c, hcF.1, hcx⟩⟩)
  · refine le_antisymm hx.2 ?_
    -- limit from the left
    have ht : Tendsto P (𝓝[Ico c x] x) (𝓝 (P x)) :=
      ((hc x hxD).mono (Ico_subset_Icc_self.trans ((Icc_subset_Icc_right hx.1.2).trans hsub)))
    have : (𝓝[Ico c x] x).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hcx]; infer_instance
    refine ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun θ h => ?_)
    exact (hbelow θ (hsub ⟨h.1, h.2.le.trans hx.1.2⟩) h.2).2.le
  · exact fun θ h => not_lt.1 fun h' => h.2 (hbelow θ h.1 h')

/-- KJ-S3 for the reverse ordering. -/
theorem trichotomy_upper (hD : D.OrdConnected) (hP : MonotoneOn P D) (hc : ContinuousOn P D) (R : ℝ) :
    failureSet D P R = ∅ ∨ failureSet D P R = D ∨
      ∃ x ∈ D, failureSet D P R = D ∩ Ioi x ∧ P x = R ∧ IsGreatest (D \ failureSet D P R) x ∧ (D ∩ Ioi x).Nonempty := by
  -- reflect the axis
  have hD' : (Neg.neg ⁻¹' D).OrdConnected := ⟨fun a ha b hb θ hθ => hD.out hb ha ⟨neg_le_neg hθ.2, neg_le_neg hθ.1⟩⟩
  have e : failureSet (Neg.neg ⁻¹' D) (fun θ => P (-θ)) R = Neg.neg ⁻¹' failureSet D P R := rfl
  have back : ∀ A B : Set ℝ, Neg.neg ⁻¹' A = Neg.neg ⁻¹' B → A = B := fun A B h => by
    ext θ
    have := Set.ext_iff.1 h (-θ)
    simpa only [mem_preimage, neg_neg] using this
  rcases trichotomy_lower hD' (P := fun θ => P (-θ)) (fun a ha b hb h => hP hb ha (neg_le_neg h))
    (hc.comp continuous_neg.continuousOn fun θ h => h) R with h | h | ⟨x, hx, h1, h2, h3, h4⟩
  · exact .inl (back _ _ (by rw [← e, h]; rfl))
  · exact .inr (.inl (back _ _ (by rw [← e, h])))
  · refine .inr (.inr ⟨-x, hx, back _ _ ?_, h2, ⟨⟨hx, h3.1.2⟩, fun θ h => ?_⟩, ?_⟩)
    · rw [← e, h1]
      ext θ
      simp
    · have := h3.2 (show -θ ∈ (Neg.neg ⁻¹' D) \ failureSet (Neg.neg ⁻¹' D) (fun θ => P (-θ)) R by
        rw [e]; exact ⟨by simpa using h.1, by simpa using h.2⟩)
      linarith
    · obtain ⟨y, hy, hyx⟩ := h4
      exact ⟨-y, hy, show -x < -y from neg_lt_neg hyx⟩

/-- The same with openness in place of continuity: an initial segment that is relatively open. -/
theorem trichotomy_open {F U : Set ℝ} (hD : D.OrdConnected) (hF : F ⊆ D) (hini : ∀ θ ∈ F, ∀ η ∈ D, η ≤ θ → η ∈ F) (hU : IsOpen U)
    (e : F = D ∩ U) : F = ∅ ∨ F = D ∨ ∃ x ∈ D, F = D ∩ Iio x := by
  rcases F.eq_empty_or_nonempty with h | ⟨c, hcF⟩
  · exact .inl h
  by_cases hA : ∀ θ ∈ D, θ ∈ F
  · exact .inr (.inl (Subset.antisymm hF hA))
  push Not at hA
  obtain ⟨v, hv, hvF⟩ := hA
  have hlow : ∀ y ∈ D \ F, c ≤ y := fun y hy => le_of_not_ge fun h => hy.2 (hini c hcF y hy.1 h)
  have hbd : BddBelow (D \ F) := ⟨c, hlow⟩
  have hne : (D \ F).Nonempty := ⟨v, hv, hvF⟩
  set x := sInf (D \ F)
  have hcx : c ≤ x := le_csInf hne hlow
  have hxv : x ≤ v := csInf_le hbd ⟨hv, hvF⟩
  have hx : x ∈ D := hD.out (hF hcF) hv ⟨hcx, hxv⟩
  have hbelow : ∀ θ ∈ D, θ < x → θ ∈ F := fun θ hθ h => by
    by_contra hcon
    exact absurd (csInf_le hbd ⟨hθ, hcon⟩) (not_le.2 h)
  have hxF : x ∉ F := fun h => by
    have hxU : x ∈ U := (e ▸ h : x ∈ D ∩ U).2
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU x hxU
    obtain ⟨y, hy, hlt⟩ := exists_lt_of_csInf_lt hne (show x < x + ε by linarith)
    have hxy : x ≤ y := csInf_le hbd hy
    refine hy.2 (e ▸ ⟨hy.1, hb ?_⟩)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  exact .inr (.inr ⟨x, hx, Subset.antisymm (fun θ hθ => ⟨hF hθ, show θ < x from not_le.1 fun h => hxF (hini θ hθ x hx h)⟩)
    fun θ hθ => hbelow θ hθ.1 hθ.2⟩)

/-- KJ-S4. For a nonnegative non-increasing curve, every failure set with positive tolerance is relatively open iff the curve is
continuous from the right. -/
theorem open_iff_right_continuous (hP : AntitoneOn P D) (h0 : ∀ θ ∈ D, 0 ≤ P θ) :
    (∀ R > 0, ∃ U, IsOpen U ∧ failureSet D P R = D ∩ U) ↔ ∀ x ∈ D, ContinuousWithinAt P (D ∩ Ici x) x := by
  constructor
  · intro h x hx
    refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
    · by_cases hr0 : r < 0
      · filter_upwards [self_mem_nhdsWithin] with θ hθ
        exact hr0.trans_le (h0 θ hθ.1)
      · -- a tolerance between `r` and `P x`
        obtain ⟨R, hR1, hR2⟩ := exists_between hr
        obtain ⟨U, hU, e⟩ := h R ((not_lt.1 hr0).trans_lt hR1)
        have hxU : x ∈ D ∩ U := e ▸ (⟨hx, hR2⟩ : x ∈ failureSet D P R)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU.2)] with θ hθ hθU
        have : θ ∈ failureSet D P R := e ▸ ⟨hθ.1, hθU⟩
        exact hR1.trans this.2
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact (hP hx hθ.1 hθ.2).trans_lt hr
  · intro h R _
    -- around each point of the failure set
    have key : ∀ x ∈ failureSet D P R, ∃ V, IsOpen V ∧ x ∈ V ∧ D ∩ V ⊆ failureSet D P R := fun x hx => by
      have hmem : {θ | R < P θ} ∈ 𝓝[D ∩ Ici x] x := (h x hx.1).eventually (lt_mem_nhds hx.2)
      obtain ⟨V, hV, hxV, hVs⟩ := mem_nhdsWithin.1 hmem
      refine ⟨V, hV, hxV, fun θ hθ => ?_⟩
      rcases le_total θ x with hle | hle
      · exact initial_segment hP R hx hθ.1 hle
      · exact ⟨hθ.1, hVs ⟨hθ.2, hθ.1, hle⟩⟩
    choose! V hV hxV hVs using key
    refine ⟨⋃ x ∈ failureSet D P R, V x, isOpen_biUnion fun x hx => hV x hx, Subset.antisymm (fun θ hθ => ⟨hθ.1, mem_biUnion hθ (hxV θ hθ)⟩) ?_⟩
    rintro θ ⟨hθ, hU⟩
    obtain ⟨x, hx, hθV⟩ := mem_iUnion₂.1 hU
    exact hVs x hx ⟨hθ, hθV⟩

/-- KJ-S5. Thresholds of Empty and All. The approach direction of Theorem 2.2 becomes "the infimum is attained or not". -/
theorem thresholds (hne : D.Nonempty) (hb : BddAbove (P '' D)) (hb' : BddBelow (P '' D)) (R : ℝ) :
    (failureSet D P R = ∅ ↔ sSup (P '' D) ≤ R) ∧
      (failureSet D P R = D ↔ R < sInf (P '' D) ∨ (R = sInf (P '' D) ∧ ∀ θ ∈ D, P θ ≠ R)) := by
  have hne' := hne.image P
  constructor
  · rw [csSup_le_iff hb hne', eq_empty_iff_forall_notMem]
    constructor
    · rintro h _ ⟨θ, hθ, rfl⟩
      exact not_lt.1 fun h' => h θ ⟨hθ, h'⟩
    · exact fun h θ hθ => absurd hθ.2 (not_lt.2 (h _ ⟨θ, hθ.1, rfl⟩))
  · have hall : failureSet D P R = D ↔ ∀ θ ∈ D, R < P θ :=
      ⟨fun h θ hθ => (h.symm ▸ hθ : θ ∈ failureSet D P R).2, fun h => Subset.antisymm (fun θ h' => h'.1) fun θ hθ => ⟨hθ, h θ hθ⟩⟩
    rw [hall]
    constructor
    · intro h
      have : R ≤ sInf (P '' D) := le_csInf hne' (by rintro _ ⟨θ, hθ, rfl⟩; exact (h θ hθ).le)
      rcases this.lt_or_eq with h' | h'
      · exact .inl h'
      · exact .inr ⟨h', fun θ hθ => (h θ hθ).ne'⟩
    · rintro (h | ⟨h, h'⟩) θ hθ
      · exact h.trans_le (csInf_le hb' ⟨θ, hθ, rfl⟩)
      · exact lt_of_le_of_ne (h ▸ csInf_le hb' ⟨θ, hθ, rfl⟩) (h' θ hθ).symm

/-- KJ-S6. The limits at the ends, which H2′ asks for, exist for every bounded non-increasing curve. -/
theorem limits_exist :
    (∀ {a b : ℝ}, a < b → ∀ {P : ℝ → ℝ}, AntitoneOn P (Ioo a b) → BddAbove (P '' Ioo a b) → BddBelow (P '' Ioo a b) →
      Tendsto P (𝓝[>] a) (𝓝 (sSup (P '' Ioo a b))) ∧ Tendsto P (𝓝[<] b) (𝓝 (sInf (P '' Ioo a b)))) ∧
    ∀ {P : ℝ → ℝ}, Antitone P → BddAbove (range P) → BddBelow (range P) →
      Tendsto P atBot (𝓝 (⨆ θ, P θ)) ∧ Tendsto P atTop (𝓝 (⨅ θ, P θ)) := by
  refine ⟨fun {a b} hab {P} hP h1 h2 => ⟨?_, ?_⟩, fun {P} hP h1 h2 => ⟨tendsto_atBot_ciSup hP h1, tendsto_atTop_ciInf hP h2⟩⟩
  · rw [← nhdsWithin_Ioo_eq_nhdsGT hab]
    refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
    · obtain ⟨_, ⟨c, hc, rfl⟩, hrc⟩ := exists_lt_of_lt_csSup ((nonempty_Ioo.2 hab).image P) hr
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc.1)] with θ hθ h
      exact hrc.trans_le (hP hθ hc (le_of_lt h))
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact (le_csSup h1 ⟨θ, hθ, rfl⟩).trans_lt hr
  · rw [← nhdsWithin_Ioo_eq_nhdsLT hab]
    refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact hr.trans_le (csInf_le h2 ⟨θ, hθ, rfl⟩)
    · obtain ⟨_, ⟨c, hc, rfl⟩, hrc⟩ := exists_lt_of_csInf_lt ((nonempty_Ioo.2 hab).image P) hr
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hc.2)] with θ hθ h
      exact (hP hc hθ (le_of_lt h)).trans_lt hrc

/-- KJ-S7, first half. With `P ≥ R` in place of `P > R` the right end is closed. -/
theorem nonstrict_lower (hD : D.OrdConnected) (hP : AntitoneOn P D) (hc : ContinuousOn P D) (R : ℝ) :
    {θ | θ ∈ D ∧ R ≤ P θ} = ∅ ∨ {θ | θ ∈ D ∧ R ≤ P θ} = D ∨ ∃ x ∈ D, {θ | θ ∈ D ∧ R ≤ P θ} = D ∩ Iic x ∧ P x = R := by
  -- the complement is a failure set of `-P`, whose curve is non-decreasing
  have h := trichotomy_upper hD (P := fun θ => -P θ) (fun a ha b hb h => neg_le_neg (hP ha hb h)) hc.neg (-R)
  have e : ∀ θ, θ ∈ failureSet D (fun θ => -P θ) (-R) ↔ θ ∈ D ∧ ¬ R ≤ P θ := fun θ => by
    simp only [failureSet, mem_ofPred_eq, neg_lt_neg_iff, not_le]
  rcases h with h | h | ⟨x, hx, h1, h2, -⟩
  · refine .inr (.inl (Subset.antisymm (fun θ h' => h'.1) fun θ hθ => ⟨hθ, ?_⟩))
    by_contra hcon
    exact (h ▸ (e θ).2 ⟨hθ, hcon⟩ : θ ∈ (∅ : Set ℝ))
  · exact .inl (eq_empty_iff_forall_notMem.2 fun θ hθ => ((e θ).1 (h.symm ▸ hθ.1)).2 hθ.2)
  · refine .inr (.inr ⟨x, hx, ?_, neg_injective h2⟩)
    ext θ
    constructor
    · exact fun hθ => ⟨hθ.1, show θ ≤ x from not_lt.1 fun h' => ((e θ).1 (h1.symm ▸ (⟨hθ.1, h'⟩ : θ ∈ D ∩ Ioi x))).2 hθ.2⟩
    · refine fun hθ => ⟨hθ.1, ?_⟩
      by_contra hcon
      have h3 : x < θ := (h1 ▸ (e θ).2 ⟨hθ.1, hcon⟩ : θ ∈ D ∩ Ioi x).2
      have h4 : θ ≤ x := hθ.2
      exact absurd h3 (not_lt.2 h4)

/-- KJ-S7, second half. At a tolerance equal to a plateau value the failure set ends where the plateau begins, or earlier. -/
theorem plateau_excluded (hP : AntitoneOn P D) {R u v : ℝ} (hu : u ∈ D) (h0 : u ≤ v) (huv : ∀ θ ∈ D, u ≤ θ → θ ≤ v → P θ = R) :
    failureSet D P R ⊆ Iio u ∧ ∀ θ ∈ D, u ≤ θ → θ ≤ v → θ ∉ failureSet D P R := by
  have hPu : P u ≤ R := (huv u hu le_rfl h0).le
  exact ⟨fun θ hθ => not_le.1 fun h => absurd (hθ.2.trans_le (hP hu hθ.1 h)) (not_lt.2 hPu), fun θ hθ h1 h2 h3 => absurd (huv θ hθ h1 h2) h3.2.ne'⟩

end Real

end RLT.KF006
