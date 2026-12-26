module

public import SublogLookahead.InformationTheory.GraphEntropy.PackingTypicality

@[expose] public section

/-! Typical empirical distributions control sample averages of finite-alphabet costs. -/

namespace SublogLookahead.InformationTheory.GraphEntropy

open MeasureTheory Finset

/-- Empirical typicality controls the sample mean of every real cost
function on the finite source alphabet. -/
theorem abs_sample_cost_sub_mean_le_of_empiricalPackingTypical {A : Type*} [Fintype A]
    [MeasurableSpace A] (P : Measure A) (f : A → ℝ) {n : ℕ} {τ : ℝ}
    {w : Fin n → A} (hw : w ∈ empiricalPackingTypical P n τ) :
    |(∑ i, f (w i)) / (n : ℝ) - ∑ a, P.real {a} * f a| ≤ τ * ∑ a, |f a| := by
  classical
  let hit (a : A) (i : Fin n) := ({a} : Set A).indicator (1 : A → ℝ) (w i)
  let freq (a : A) := (∑ i, hit a i) / (n : ℝ)
  have coord (a : A) : |freq a - P.real {a}| ≤ τ := hw a
  have every (i : Fin n) : (∑ a, hit a i * f a) = f (w i) := by
    rw [Finset.sum_eq_single (w i)]
    · simp [hit]
    · intro a _ h
      simp [hit, Ne.symm h]
    · simp
  have timeMean : (∑ i, f (w i)) / (n : ℝ) = ∑ a, freq a * f a := by
    rw [← Finset.sum_congr rfl (fun i _ => every i), Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul, mul_div_right_comm]
  rw [timeMean, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (coord a) (abs_nonneg _)

end SublogLookahead.InformationTheory.GraphEntropy
