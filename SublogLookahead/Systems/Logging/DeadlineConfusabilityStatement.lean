module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! Confusability and exact decoding at deadlines within a finite block. -/

namespace SublogLookahead.Systems.Logging

/-- The side coordinates that a decoder can read at source position `i`. -/
abbrev DeadlineSidePrefix {n : ℕ} (Y : Type*) (i : Fin n) (d : ℕ) :=
  {j : Fin n // j.val ≤ i.val + d} → Y

/-- A side prefix is possible for a source word if every observed channel entry is positive. -/
def IsPositiveDeadlinePrefix {X Y : Type*} {n d : ℕ} {i : Fin n}
    (K : X → Y → ℝ) (s : Fin n → X) (y : DeadlineSidePrefix Y i d) : Prop :=
  ∀ j, 0 < K (s j.val) (y j)

/-- Two source words conflict if they require different answers at a deadline inside
the block and can produce the same side prefix there. -/
def deadlineGraph {X Y : Type*} (n d : ℕ) (K : X → Y → ℝ) :
    SimpleGraph (Fin n → X) where
  Adj s t := ∃ i : Fin n, i.val + d < n ∧ s i ≠ t i ∧
    ∃ y : DeadlineSidePrefix Y i d,
      IsPositiveDeadlinePrefix K s y ∧ IsPositiveDeadlinePrefix K t y
  symm := ⟨by
    rintro s t ⟨i, hi, hne, y, hs, ht⟩
    exact ⟨i, hi, hne.symm, y, ht, hs⟩⟩
  loopless := ⟨by
    rintro s ⟨i, _, hne, _, _, _⟩
    exact hne rfl⟩

universe u v

/-- A class of source words admits exact decoding from the available side prefix at
every deadline inside the block if and only if it is independent in the deadline graph.
This is the support condition for the auxiliary in Weissman and El Gamal (2006),
Theorem 6. -/
def DeadlineIndependentSetDecoding : Prop :=
  ∀ {X : Type u} {Y : Type v} [Nonempty X] {n d : ℕ}
    (K : X → Y → ℝ) (T : Set (Fin n → X)),
    (deadlineGraph n d K).IsIndepSet T ↔
      ∃ recover : (i : Fin n) → DeadlineSidePrefix Y i d → X,
        ∀ (s : Fin n → X), s ∈ T → ∀ (i : Fin n), i.val + d < n →
          ∀ y : DeadlineSidePrefix Y i d, IsPositiveDeadlinePrefix K s y → recover i y = s i

end SublogLookahead.Systems.Logging
