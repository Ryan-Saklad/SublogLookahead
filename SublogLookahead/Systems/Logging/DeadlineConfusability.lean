module

public import SublogLookahead.Systems.Logging.DeadlineConfusabilityStatement
public import SublogLookahead.Systems.Logging.FiniteSideInformationStatement
public import SublogLookahead.Foundations.Probability.MassOverlap

@[expose] public section

/-! Independent sets and pairwise errors for side-information deadlines. -/

namespace SublogLookahead.Systems.Logging

open Foundations.Probability

theorem deadlineGraph_isIndepSet_iff : DeadlineIndependentSetDecoding := by
  classical
  intro X Y _ n d K T
  constructor
  · intro independent
    have chooseAnswer (i : Fin n) (y : DeadlineSidePrefix Y i d) :
        ∃ a : X, ∀ s : Fin n → X, s ∈ T → i.val + d < n →
          IsPositiveDeadlinePrefix K s y → a = s i := by
      by_cases hit : ∃ t ∈ T, i.val + d < n ∧ IsPositiveDeadlinePrefix K t y
      · obtain ⟨t, ht, hi, hty⟩ := hit
        refine ⟨t i, fun s hs _ hsy => ?_⟩
        by_contra hne
        have hts : t ≠ s := fun h => hne (congrFun h i)
        exact independent ht hs hts ⟨i, hi, hne, y, hty, hsy⟩
      · exact ⟨Classical.choice inferInstance, fun s hs hi hsy =>
          (hit ⟨s, hs, hi, hsy⟩).elim⟩
    exact ⟨fun i y => Classical.choose (chooseAnswer i y),
      fun s hs i hi y hsy => Classical.choose_spec (chooseAnswer i y) s hs hi hsy⟩
  · rintro ⟨recover, correct⟩ s hs t ht _ ⟨i, hi, hne, y, hsy, hty⟩
    exact hne ((correct s hs i hi y hsy).symm.trans (correct t ht i hi y hty))

/-- The independent-set decoder uses the existing finite side-information decoder
interface, with a single message and correctness required at deadlines inside the block. -/
theorem deadlineGraph_isIndepSet_iff_decoder {X Y : Type*} [Nonempty X] {n d : ℕ}
    (K : X → Y → ℝ) (T : Set (Fin n → X)) :
    (deadlineGraph n d K).IsIndepSet T ↔
      ∃ recover : FiniteSideInformationDecoder n d Unit X Y,
        ∀ (s : Fin n → X), s ∈ T → ∀ (i : Fin n), i.val + d < n →
          ∀ y : DeadlineSidePrefix Y i d, IsPositiveDeadlinePrefix K s y →
            recover () i (fun j hj => y ⟨j, hj⟩) = s i := by
  rw [deadlineGraph_isIndepSet_iff K T]
  constructor
  · rintro ⟨recover, correct⟩
    exact ⟨fun _ i y => recover i (fun j => y j.val j.property), correct⟩
  · rintro ⟨recover, correct⟩
    exact ⟨fun i y => recover () i (fun j hj => y ⟨j, hj⟩), correct⟩

/-- When each source symbol admits a positive channel output, testing the decoder
on all compatible full side words is equivalent to testing it on the available
prefix at each deadline. -/
theorem deadlineGraph_isIndepSet_iff_full_words {X Y : Type*} [Nonempty X] {n d : ℕ}
    (K : X → Y → ℝ) (hK : ∀ x, ∃ y, 0 < K x y) (T : Set (Fin n → X)) :
    (deadlineGraph n d K).IsIndepSet T ↔
      ∃ recover : FiniteSideInformationDecoder n d Unit X Y,
        ∀ (s : Fin n → X), s ∈ T → ∀ (y : Fin n → Y),
          (∀ j, 0 < K (s j) (y j)) → ∀ (i : Fin n), i.val + d < n →
            recover () i (fun j _ => y j) = s i := by
  rw [deadlineGraph_isIndepSet_iff_decoder K T]
  constructor
  · rintro ⟨recover, correct⟩
    exact ⟨recover, fun s hs y hy i hi =>
      correct s hs i hi (fun j => y j.val) (fun j => hy j.val)⟩
  · rintro ⟨recover, correct⟩
    refine ⟨recover, fun s hs i hi y hy => ?_⟩
    let full (j : Fin n) : Y :=
      if hj : j.val ≤ i.val + d then y ⟨j, hj⟩ else Classical.choose (hK (s j))
    have valid (j : Fin n) : 0 < K (s j) (full j) := by
      by_cases hj : j.val ≤ i.val + d
      · simpa only [full, dite_eq_left hj] using hy ⟨j, hj⟩
      · simpa only [full, dite_eq_right hj] using Classical.choose_spec (hK (s j))
    have sameInput :
        (fun (j : Fin n) (hj : j.val ≤ i.val + d) => y ⟨j, hj⟩) = (fun j _ => full j) := by
      funext j hj
      simp only [full, dite_eq_left hj]
    rw [sameInput]
    exact correct s hs full valid i hi

/-- Under any decoder, the sum of two coordinate error masses is at least the
product of the row overlaps through that coordinate's deadline. -/
theorem deadline_productOverlap_le_sum_errors {X Y : Type*} [Fintype Y] {n d : ℕ}
    (K : X → Y → ℝ) (hK : ∀ x y, 0 ≤ K x y) {s t : Fin n → X} {i : Fin n}
    (hne : s i ≠ t i) (recover : DeadlineSidePrefix Y i d → X) :
    (∏ j : {j : Fin n // j.val ≤ i.val + d}, massOverlap (K (s j.val)) (K (t j.val))) ≤
      eventMass (fun y : DeadlineSidePrefix Y i d => ∏ j, K (s j.val) (y j))
        {y | recover y ≠ s i} +
      eventMass (fun y : DeadlineSidePrefix Y i d => ∏ j, K (t j.val) (y j))
        {y | recover y ≠ t i} := by
  exact prod_massOverlap_le_sum_errors (p := fun j => K (s j.val)) (q := fun j => K (t j.val))
    (fun j y => hK (s j.val) y) (fun j y => hK (t j.val) y) hne recover

/-- A uniform lower bound on positive row overlaps gives a pairwise error floor at
an interior deadline witnessing any edge of the deadline graph. -/
theorem deadlineGraph_adj_error_floor {X Y : Type*} [Fintype Y] {n d : ℕ}
    (K : X → Y → ℝ) (hK : ∀ x y, 0 ≤ K x y) {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (floor : ∀ x x', (∃ y, 0 < K x y ∧ 0 < K x' y) → β ≤ massOverlap (K x) (K x'))
    {s t : Fin n → X} (edge : (deadlineGraph n d K).Adj s t)
    (recover : (i : Fin n) → DeadlineSidePrefix Y i d → X) :
    ∃ i : Fin n, i.val + d < n ∧
      β ^ n ≤ eventMass (fun y : DeadlineSidePrefix Y i d => ∏ j, K (s j.val) (y j))
          {y | recover i y ≠ s i} +
        eventMass (fun y : DeadlineSidePrefix Y i d => ∏ j, K (t j.val) (y j))
          {y | recover i y ≠ t i} := by
  classical
  obtain ⟨i, hi, hne, y, hsy, hty⟩ := edge
  let J := {j : Fin n // j.val ≤ i.val + d}
  have card : Fintype.card J ≤ n := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (Subtype.val : J → Fin n) Subtype.val_injective
  refine ⟨i, hi, ?_⟩
  calc
    β ^ n ≤ β ^ Fintype.card J := pow_le_pow_of_le_one hβ hβ₁ card
    _ = ∏ _j : J, β := by simp
    _ ≤ ∏ j : J, massOverlap (K (s j.val)) (K (t j.val)) :=
      Finset.prod_le_prod₀ (fun _ _ => hβ) (fun j _ => floor _ _ ⟨y j, hsy j, hty j⟩)
    _ ≤ _ := deadline_productOverlap_le_sum_errors K hK hne (recover i)

end SublogLookahead.Systems.Logging
