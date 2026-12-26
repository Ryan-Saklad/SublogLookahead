module

public import SublogLookahead.Foundations.Probability.Product
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-! # Elementary exponential and product-expectation bounds -/

namespace SublogLookahead.Foundations.Probability

open Real Finset

noncomputable section

/-- `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`. -/
theorem exp_neg_le_one_sub_add_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have hpos : 0 < 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  have hexp : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have prod : 1 ≤ (1 - x + x ^ 2 / 2) * exp x := by
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
    have hx4 : 0 ≤ x ^ 4 := pow_nonneg hx 4
    have hx5 : 0 ≤ x ^ 5 := pow_nonneg hx 5
    calc (1 : ℝ) ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) := by nlinarith
      _ ≤ (1 - x + x ^ 2 / 2) * exp x := mul_le_mul_of_nonneg_left hexp hpos.le
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos x)]
  exact prod

section ProductExpectation

variable {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*} [∀ i, Fintype (V i)]

/-- Expectations of products of coordinate functions factorize under the product law. -/
theorem sum_tensor_mul_prod (p g : (i : I) → V i → ℝ) :
    ∑ r, tensor p r * ∏ i, g i (r i) = ∏ i, ∑ x, p i x * g i x := by
  rw [Finset.prod_univ_sum]
  refine Fintype.sum_congr _ _ fun r => ?_
  rw [tensor, ← Finset.prod_mul_distrib]

end ProductExpectation

end

end SublogLookahead.Foundations.Probability
