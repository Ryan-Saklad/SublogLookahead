module

public import SublogLookahead.Foundations.Probability.ProductMeasureCore
public import SublogLookahead.Systems.Logging.DeadlineFirstDifference
public import SublogLookahead.Systems.Logging.FixedDeadlineWordError

@[expose] public section

/-! Local decisions on a block with a fixed message and fixed earlier side observations. -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Finset Foundations.Probability
open InformationTheory.SourceCoding (mass_atoms_eq)

variable {X Y M : Type*} [Fintype Y] {K : X → Y → ℝ} {k d : ℕ}

/-- A test of all the deadlines that expire before the block ends. -/
def deadlineInteriorCorrect (dec : FiniteSideInformationDecoder k d M X Y)
    (m : M) (v : Fin k → X) (y : Fin k → Y) : Prop :=
  ∀ i : Fin k, i.val + d < k → dec m i (fun j _ => y j) = v i

/-- At the first disputed deadline the common past makes no contribution
to the product of row overlaps. At most `d+1` factors can differ from one. -/
theorem deadlineGraph_first_overlap (hK : IsRowStochastic K)
    {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (floor : ∀ x x', (∃ y, 0 < K x y ∧ 0 < K x' y) → β ≤ massOverlap (K x) (K x'))
    {s t : Fin k → X} (edge : (deadlineGraph k d K).Adj s t) :
    ∃ i : Fin k, i.val + d < k ∧ s i ≠ t i ∧
      β^(d+1) ≤ ∏ j : {j : Fin k // j.val ≤ i.val + d},
        massOverlap (K (s j.val)) (K (t j.val)) := by
  classical
  obtain ⟨i, hi, ne, before, shares⟩ :=
    (deadlineGraph_adj_iff_first_difference K (fun x => (hK.row x).exists_pos) s t).mp edge
  refine ⟨i, hi, ne, ?_⟩
  let I := {j : Fin k // j.val ≤ i.val + d}
  let past (j : I) := j.val < i
  let overlap (j : I) := massOverlap (K (s j.val)) (K (t j.val))
  have first : (∏ j : Subtype past, overlap j.val) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    simp [overlap, before _ j.property, massOverlap, (hK.row _).sum_eq_one]
  let J := {j : I // ¬past j}
  have lo (j : J) : i ≤ j.val.val := le_of_not_gt j.property
  have card : Fintype.card J ≤ d+1 := by
    let offset (j : J) : Fin (d+1) :=
      ⟨j.val.val.val - i.val, by have := j.val.property; omega⟩
    refine (Fintype.card_le_of_injective offset ?_).trans (by simp)
    intro a b eq
    have eq' := congrArg Fin.val eq
    change a.val.val.val - i.val = b.val.val.val - i.val at eq'
    have ha := lo a
    have hb := lo b
    exact Subtype.ext (Subtype.ext (Fin.ext (by omega)))
  rw [← Fintype.prod_subtype_mul_prod_subtype past overlap, first, one_mul]
  calc
    β ^ (d+1) ≤ β ^ Fintype.card J := pow_le_pow_of_le_one hβ hβ₁ card
    _ = ∏ _j : J, β := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hβ)
      (fun j _ => floor _ _ (shares _ (lo j) j.val.property))

variable [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- If two words conflict at a deadline, the sum of their conditional probabilities
of failing an interior decision is at least the overlap through the first conflict. -/
theorem deadlineInteriorError_add_ge (hK : IsRowStochastic K)
    {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (floor : ∀ x x', (∃ y, 0 < K x y ∧ 0 < K x' y) → β ≤ massOverlap (K x) (K x'))
    {s t : Fin k → X} (edge : (deadlineGraph k d K).Adj s t)
    (dec : FiniteSideInformationDecoder k d M X Y) (m : M) :
    β^(d+1) ≤
      eventMass (tensor (fun j => K (s j))) {y | ¬deadlineInteriorCorrect dec m s y} +
      eventMass (tensor (fun j => K (t j))) {y | ¬deadlineInteriorCorrect dec m t y} := by
  obtain ⟨i, hi, ne, low⟩ := deadlineGraph_first_overlap hK hβ hβ₁ floor edge
  have each (v : Fin k → X) :
      eventMass (fun y : DeadlineSidePrefix Y i d => ∏ j, K (v j.val) (y j))
        {y | dec m i (fun j hj => y ⟨j,hj⟩) ≠ v i} ≤
      eventMass (tensor (fun j => K (v j))) {y | ¬deadlineInteriorCorrect dec m v y} := by
    let μ := Measure.pi fun j => hK.toKernel (v j)
    have atoms : (fun y => μ.real {y}) = tensor (fun j => K (v j)) := by
      simp only [μ, measureReal_pi_singleton, hK.toKernel_real_singleton]
    rw [← atoms, mass_atoms_eq]
    exact deadlineCoordinateError_le_event hK dec m v i _
      (fun _ wrong ok => wrong (ok i hi))
  exact low.trans ((deadline_productOverlap_le_sum_errors K (fun x => (hK.row x).nonneg)
    ne (fun y : DeadlineSidePrefix Y i d => dec m i (fun j hj => y ⟨j,hj⟩))).trans
      (add_le_add (each s) (each t)))

end SublogLookahead.Systems.Logging
