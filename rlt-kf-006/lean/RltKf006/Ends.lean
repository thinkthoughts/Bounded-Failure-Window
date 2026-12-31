/-
RLT-KF-006, part 2: the endpoint classification for all nine types of interval, the occurrence of every form, window components.
-/
import RltKf006.Shape

namespace RLT.KF006

open Set Filter Topology

/-- KJ-E1. Continuous non-increasing curves: the left end of the failure set is that of the domain, the right end is open. -/
theorem endpoint_forms_lower (P : ℝ → ℝ) (R a b : ℝ) :
    (AntitoneOn P (Ioo a b) → ContinuousOn P (Ioo a b) → Forms (Ioo a b) (Ioo a b) (fun x => Ioo a x) (failureSet (Ioo a b) P R)) ∧
    (AntitoneOn P (Ico a b) → ContinuousOn P (Ico a b) → Forms (Ico a b) (Ioo a b) (fun x => Ico a x) (failureSet (Ico a b) P R)) ∧
    (AntitoneOn P (Ioc a b) → ContinuousOn P (Ioc a b) → Forms (Ioc a b) (Ioc a b) (fun x => Ioo a x) (failureSet (Ioc a b) P R)) ∧
    (AntitoneOn P (Icc a b) → ContinuousOn P (Icc a b) → Forms (Icc a b) (Ioc a b) (fun x => Ico a x) (failureSet (Icc a b) P R)) ∧
    (AntitoneOn P (Ioi a) → ContinuousOn P (Ioi a) → Forms (Ioi a) (Ioi a) (fun x => Ioo a x) (failureSet (Ioi a) P R)) ∧
    (AntitoneOn P (Ici a) → ContinuousOn P (Ici a) → Forms (Ici a) (Ioi a) (fun x => Ico a x) (failureSet (Ici a) P R)) ∧
    (AntitoneOn P (Iio b) → ContinuousOn P (Iio b) → Forms (Iio b) (Iio b) (fun x => Iio x) (failureSet (Iio b) P R)) ∧
    (AntitoneOn P (Iic b) → ContinuousOn P (Iic b) → Forms (Iic b) (Iic b) (fun x => Iio x) (failureSet (Iic b) P R)) ∧
    (AntitoneOn P univ → ContinuousOn P univ → Forms univ univ (fun x => Iio x) (failureSet univ P R)) := by
  have key : ∀ (D X : Set ℝ) (seg : ℝ → Set ℝ), D.OrdConnected → (∀ x ∈ D, (D ∩ Iio x).Nonempty → x ∈ X ∧ D ∩ Iio x = seg x) →
      AntitoneOn P D → ContinuousOn P D → Forms D X seg (failureSet D P R) := fun D X seg hD hs hP hc => by
    rcases trichotomy_lower hD hP hc R with h | h | ⟨x, hx, h1, -, -, h4⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨x, (hs x hx h4).1, h1.trans (hs x hx h4).2⟩)
  refine ⟨key _ _ _ ordConnected_Ioo ?_, key _ _ _ ordConnected_Ico ?_, key _ _ _ ordConnected_Ioc ?_, key _ _ _ ordConnected_Icc ?_,
    key _ _ _ ordConnected_Ioi ?_, key _ _ _ ordConnected_Ici ?_, key _ _ _ ordConnected_Iio ?_, key _ _ _ ordConnected_Iic ?_,
    key _ _ _ ordConnected_univ ?_⟩ <;>
  · rintro x hx ⟨y, hy, hyx⟩
    simp only [mem_Ioo, mem_Ico, mem_Ioc, mem_Icc, mem_Ioi, mem_Ici, mem_Iio, mem_Iic, mem_univ] at hx hy hyx ⊢
    constructor
    · first | trivial | grind
    ext θ
    simp only [mem_inter_iff, mem_Ioo, mem_Ico, mem_Ioc, mem_Icc, mem_Ioi, mem_Ici, mem_Iio, mem_Iic, mem_univ]
    try grind

/-- KJ-E2. Continuous non-decreasing curves: the right end of the failure set is that of the domain, the left end is open. -/
theorem endpoint_forms_upper (P : ℝ → ℝ) (R a b : ℝ) :
    (MonotoneOn P (Ioo a b) → ContinuousOn P (Ioo a b) → Forms (Ioo a b) (Ioo a b) (fun x => Ioo x b) (failureSet (Ioo a b) P R)) ∧
    (MonotoneOn P (Ico a b) → ContinuousOn P (Ico a b) → Forms (Ico a b) (Ico a b) (fun x => Ioo x b) (failureSet (Ico a b) P R)) ∧
    (MonotoneOn P (Ioc a b) → ContinuousOn P (Ioc a b) → Forms (Ioc a b) (Ioo a b) (fun x => Ioc x b) (failureSet (Ioc a b) P R)) ∧
    (MonotoneOn P (Icc a b) → ContinuousOn P (Icc a b) → Forms (Icc a b) (Ico a b) (fun x => Ioc x b) (failureSet (Icc a b) P R)) ∧
    (MonotoneOn P (Ioi a) → ContinuousOn P (Ioi a) → Forms (Ioi a) (Ioi a) (fun x => Ioi x) (failureSet (Ioi a) P R)) ∧
    (MonotoneOn P (Ici a) → ContinuousOn P (Ici a) → Forms (Ici a) (Ici a) (fun x => Ioi x) (failureSet (Ici a) P R)) ∧
    (MonotoneOn P (Iio b) → ContinuousOn P (Iio b) → Forms (Iio b) (Iio b) (fun x => Ioo x b) (failureSet (Iio b) P R)) ∧
    (MonotoneOn P (Iic b) → ContinuousOn P (Iic b) → Forms (Iic b) (Iio b) (fun x => Ioc x b) (failureSet (Iic b) P R)) ∧
    (MonotoneOn P univ → ContinuousOn P univ → Forms univ univ (fun x => Ioi x) (failureSet univ P R)) := by
  have key : ∀ (D X : Set ℝ) (seg : ℝ → Set ℝ), D.OrdConnected → (∀ x ∈ D, (D ∩ Ioi x).Nonempty → x ∈ X ∧ D ∩ Ioi x = seg x) →
      MonotoneOn P D → ContinuousOn P D → Forms D X seg (failureSet D P R) := fun D X seg hD hs hP hc => by
    rcases trichotomy_upper hD hP hc R with h | h | ⟨x, hx, h1, -, -, h4⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨x, (hs x hx h4).1, h1.trans (hs x hx h4).2⟩)
  refine ⟨key _ _ _ ordConnected_Ioo ?_, key _ _ _ ordConnected_Ico ?_, key _ _ _ ordConnected_Ioc ?_, key _ _ _ ordConnected_Icc ?_,
    key _ _ _ ordConnected_Ioi ?_, key _ _ _ ordConnected_Ici ?_, key _ _ _ ordConnected_Iio ?_, key _ _ _ ordConnected_Iic ?_,
    key _ _ _ ordConnected_univ ?_⟩ <;>
  · rintro x hx ⟨y, hy, hyx⟩
    simp only [mem_Ioo, mem_Ico, mem_Ioc, mem_Icc, mem_Ioi, mem_Ici, mem_Iio, mem_Iic, mem_univ] at hx hy hyx ⊢
    constructor
    · first | trivial | grind
    ext θ
    simp only [mem_inter_iff, mem_Ioo, mem_Ico, mem_Ioc, mem_Icc, mem_Ioi, mem_Ici, mem_Iio, mem_Iic, mem_univ]
    try grind

/-- KJ-E3. Every form occurs: on any domain, for every point `x`, some continuous non-increasing curve with values in `[0, 1]` has the
failure set `D ∩ (-∞, x)` at the tolerance 1/2; constants give Empty and All. -/
theorem every_form_occurs (D : Set ℝ) (x : ℝ) : ∃ P : ℝ → ℝ, Antitone P ∧ Continuous P ∧ (∀ θ, 0 ≤ P θ ∧ P θ ≤ 1) ∧
    failureSet D P (1 / 2) = D ∩ Iio x ∧ failureSet D (fun _θ => 0) (1 / 2) = ∅ ∧ failureSet D (fun _θ => 1) (1 / 2) = D := by
  refine ⟨fun θ => max 0 (min 1 (1 / 2 + (x - θ))), fun a b h => ?_, by fun_prop, fun θ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_, ?_, ?_⟩
  · exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
  · ext θ
    simp only [failureSet, mem_ofPred_eq, mem_inter_iff, mem_Iio]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hcon
      have h1 : min 1 (1 / 2 + (x - θ)) ≤ 1 / 2 := (min_le_right _ _).trans (by linarith [not_lt.1 hcon])
      exact absurd h (not_lt.2 (max_le (by norm_num) h1))
    · exact lt_max_of_lt_right (lt_min (by norm_num) (by linarith))
  · ext θ; simp [failureSet]
  · ext θ; simp [failureSet]; norm_num

/-- KJ-E4. On an open interval (a domain without least and greatest element), having a window in the sense of `HasWindow` is the printed
condition: some component of the failure set stays away from both ends. -/
theorem window_iff_component {D F : Set ℝ} (hD : D.OrdConnected) (hF : F ⊆ D) (hlo : ∀ x ∈ D, ∃ y ∈ D, y < x) (hhi : ∀ x ∈ D, ∃ y ∈ D, x < y) :
    HasWindow D F ↔ ∃ θ ∈ F, ∃ u ∈ D, ∃ v ∈ D, ordConnectedComponent F θ ⊆ Icc u v := by
  constructor
  · rintro ⟨θ, hθ, ⟨u, hu, huF, h1⟩, ⟨v, hv, hvF, h2⟩⟩
    refine ⟨θ, hθ, u, hu, v, hv, fun y hy => ?_⟩
    have hy' : uIcc θ y ⊆ F := hy
    constructor
    · by_contra h
      exact huF (hy' (mem_uIcc.2 (.inr ⟨(not_le.1 h).le, h1.le⟩)))
    · by_contra h
      exact hvF (hy' (mem_uIcc.2 (.inl ⟨h2.le, (not_le.1 h).le⟩)))
  · rintro ⟨θ, hθ, u, hu, v, hv, h⟩
    have hself : θ ∈ Icc u v := h (self_mem_ordConnectedComponent.2 hθ)
    refine ⟨θ, hθ, ?_, ?_⟩
    · obtain ⟨u', hu', hlt⟩ := hlo u hu
      have : ¬ uIcc θ u' ⊆ F := fun hs => absurd (h (show u' ∈ ordConnectedComponent F θ from hs)).1 (not_le.2 hlt)
      obtain ⟨y, hy, hyF⟩ := not_subset.1 this
      rw [uIcc_of_ge (hlt.le.trans hself.1)] at hy
      exact ⟨y, hD.out hu' (hF hθ) hy, hyF, lt_of_le_of_ne hy.2 fun e => hyF (e ▸ hθ)⟩
    · obtain ⟨v', hv', hlt⟩ := hhi v hv
      have : ¬ uIcc θ v' ⊆ F := fun hs => absurd (h (show v' ∈ ordConnectedComponent F θ from hs)).2 (not_le.2 hlt)
      obtain ⟨y, hy, hyF⟩ := not_subset.1 this
      rw [uIcc_of_le (hself.2.trans hlt.le)] at hy
      exact ⟨y, hD.out (hF hθ) hv' hy, hyF, lt_of_le_of_ne hy.1 fun e => hyF (e ▸ hθ)⟩

end RLT.KF006
