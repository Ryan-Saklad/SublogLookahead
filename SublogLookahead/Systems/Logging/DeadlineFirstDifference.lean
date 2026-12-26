module

public import SublogLookahead.Systems.Logging.DeadlineConfusabilityStatement
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! The first source disagreement determines whether a finite side-information deadline conflicts. -/

namespace SublogLookahead.Systems.Logging

/-- Two words conflict exactly when their first different source coordinate has
its deadline inside the block and the rows from that coordinate through its
deadline share a possible output at every position. The rows on the earlier,
common source prefix always agree. -/
theorem deadlineGraph_adj_iff_first_difference {X Y : Type*} {n d : ℕ}
    (K : X → Y → ℝ) (positive : ∀ x, ∃ y, 0 < K x y) (s t : Fin n → X) :
    (deadlineGraph n d K).Adj s t ↔
      ∃ i : Fin n, i.val + d < n ∧ s i ≠ t i ∧ (∀ j : Fin n, j < i → s j = t j) ∧
        ∀ j : Fin n, i ≤ j → j.val ≤ i.val + d → ∃ y, 0 < K (s j) y ∧ 0 < K (t j) y := by
  classical
  constructor
  · rintro ⟨i, hi, hne, side, hs, ht⟩
    let D := Finset.univ.filter fun j : Fin n => s j ≠ t j
    have hiD : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    let first := D.min' ⟨i, hiD⟩
    have hfirst : first ∈ D := D.min'_mem _
    have earlier : first ≤ i := D.min'_le i hiD
    refine ⟨first, by omega, (Finset.mem_filter.mp hfirst).2, ?_, ?_⟩
    · intro j hj
      by_contra h
      have hjD : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
      exact (not_lt_of_ge (D.min'_le j hjD)) hj
    · intro j _ hj
      have hj' : j.val ≤ i.val + d := by omega
      exact ⟨side ⟨j, hj'⟩, hs ⟨j, hj'⟩, ht ⟨j, hj'⟩⟩
  · rintro ⟨i, hi, hne, before, shares⟩
    have common (j : {j : Fin n // j.val ≤ i.val + d}) :
        ∃ y, 0 < K (s j.val) y ∧ 0 < K (t j.val) y := by
      rcases lt_or_ge j.val i with h | h
      · obtain ⟨y, hy⟩ := positive (s j.val)
        exact ⟨y, hy, before j.val h ▸ hy⟩
      · exact shares j.val h j.property
    choose side spec using common
    exact ⟨i, hi, hne, side, fun j => (spec j).1, fun j => (spec j).2⟩

end SublogLookahead.Systems.Logging
