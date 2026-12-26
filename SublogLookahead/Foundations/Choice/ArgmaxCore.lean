module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option backward.privateInPublic.warn false

/-! # Core deterministic argmax on nonempty finite types -/

namespace SublogLookahead.Foundations.Choice

noncomputable section

variable {V : Type*} [Fintype V] [Nonempty V]

/-- The set of maximisers of a score vector. -/
def maxima (s : V → ℝ) : Set V := {i | ∀ j, s j ≤ s i}

private theorem maxima_nonempty (s : V → ℝ) : (maxima s).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  exact ⟨i, fun j => hi _ (Finset.mem_univ _)⟩

set_option backward.privateInPublic true in
private def chooseSet (a : Set V) (ha : a.Nonempty) : V := ha.choose

set_option backward.privateInPublic true in
/-- Argmax of a score vector, with one deterministic tie rule depending only on the
set of maximisers. -/
def chooseMax (s : V → ℝ) : V := chooseSet (maxima s) (by exact maxima_nonempty s)

theorem chooseMax_max (s : V → ℝ) (j : V) : s j ≤ s (chooseMax s) :=
  (maxima_nonempty s).choose_spec j

theorem chooseMax_mem_maxima (s : V → ℝ) : chooseMax s ∈ maxima s := chooseMax_max s

/-- Score vectors with the same maximisers make the same choice. -/
theorem chooseMax_congr {s t : V → ℝ} (h : maxima s = maxima t) : chooseMax s = chooseMax t := by
  unfold chooseMax
  congr 1

theorem chooseMax_const (s : V → ℝ) (c : ℝ) : chooseMax (fun i => s i + c) = chooseMax s := by
  have heq : maxima (fun i => s i + c) = maxima s := by ext i; simp [maxima]
  unfold chooseMax
  congr 1

end

end SublogLookahead.Foundations.Choice
