module

public import SublogLookahead.Foundations.Probability.MassOverlapStatement

@[expose] public section

/-! Common mass bounds for finite tests of independent product laws. -/

namespace SublogLookahead.Foundations.Probability

open Finset

variable {Y : Type*} [Fintype Y]

/-- For equal total masses, common mass is total mass minus total variation. -/
theorem massOverlap_eq {p q : Y → ℝ} (mass : ∑ y, p y = ∑ y, q y) :
    massOverlap p q = (∑ y, p y) - totalVariation p q := by
  rw [totalVariation_eq mass, massOverlap, sub_sub_cancel]

theorem massOverlap_nonneg {p q : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) :
    0 ≤ massOverlap p q :=
  sum_nonneg fun y _ => le_min (hp y) (hq y)

/-- Two nonnegative finite vectors have positive common mass exactly when
some atom has positive mass under both vectors. -/
theorem massOverlap_pos_iff {p q : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) :
    0 < massOverlap p q ↔ ∃ y, 0 < p y ∧ 0 < q y := by
  constructor
  · intro positive
    by_contra! noCommon
    apply positive.not_ge
    exact sum_nonpos fun y _ =>
      (lt_or_ge 0 (p y)).elim (fun py => (min_le_right ..).trans (noCommon y py))
        (fun py => (min_le_left ..).trans py)
  · rintro ⟨y, py, qy⟩
    exact (lt_min py qy).trans_le
      (single_le_sum (f := fun z => min (p z) (q z))
        (fun z _ => le_min (hp z) (hq z)) (mem_univ y))

/-- No decoder can assign both differing target labels to the same output.
The overlap of the two laws therefore contributes to the sum of their errors. -/
theorem massOverlap_le_sum_errors {A : Type*} {p q : Y → ℝ}
    (hq : ∀ y, 0 ≤ q y) {a b : A} (different : a ≠ b)
    (decode : Y → A) :
    massOverlap p q ≤ eventMass p {y | decode y ≠ a} + eventMass q {y | decode y ≠ b} := by
  classical
  rw [massOverlap, eventMass_def, eventMass_def, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases ha : decode y = a
  · simp [ha, different]
  · by_cases hb : decode y = b
    · simp [hb, Ne.symm different]
    · simpa [ha, hb] using (min_le_left (p y) (q y)).trans (le_add_of_nonneg_right (hq y))

/-- The product of pointwise minima is dominated by each of the two product masses. -/
theorem prod_min_le_min_prod {I : Type*} {Y : I → Type*} [Fintype I]
    {p q : ∀ i, Y i → ℝ} (hp : ∀ i y, 0 ≤ p i y) (hq : ∀ i y, 0 ≤ q i y)
    (y : ∀ i, Y i) :
    (∏ i, min (p i (y i)) (q i (y i))) ≤ min (∏ i, p i (y i)) (∏ i, q i (y i)) :=
  le_min
    (prod_le_prod₀ (fun i _ => le_min (hp i _) (hq i _)) (fun _ _ => min_le_left ..))
    (prod_le_prod₀ (fun i _ => le_min (hp i _) (hq i _)) (fun _ _ => min_le_right ..))

theorem prod_massOverlap_le : FiniteProductOverlapBound := by
  intro I Y _ _ _ p q hp hq
  unfold massOverlap
  rw [Fintype.prod_sum (fun i y => min (p i y) (q i y))]
  exact sum_le_sum fun y _ => prod_min_le_min_prod hp hq y

theorem prod_massOverlap_le_sum_errors : FiniteProductTestingBound := by
  intro I Y A _ _ _ p q hp hq a b different decode
  exact (prod_massOverlap_le hp hq).trans
    (massOverlap_le_sum_errors (fun y => prod_nonneg fun i _ => hq i (y i)) different decode)

end SublogLookahead.Foundations.Probability
