module

public import SublogLookahead.Foundations.Execution.Program
public import SublogLookahead.Foundations.Probability.Product

@[expose] public section

/-! Products of nonnegative factors evaluated successively along a finite path. -/

namespace SublogLookahead.Foundations.Probability

open Foundations.Execution (Prefix restrict)

/-- If each row of a nonnegative prefix-dependent table has sum bounded by
a constant for its step, summing the path products costs at most the product
of those bounds. The table can use the full history before each step. -/
theorem sum_prod_prefix_le {A : Type*} [Fintype A] {n : ℕ}
    (F : (i : Fin n) → Prefix (fun _ => A) i → A → ℝ) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (nonneg : ∀ i h a, 0 ≤ F i h a)
    (row : ∀ i h, ∑ a, F i h a ≤ c i) :
    ∑ x : Fin n → A, ∏ i, F i (restrict x i) (x i) ≤ ∏ i, c i := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
      let empty : Prefix (fun _ : Fin (n+1) => A) 0 := fun j hj => (Fin.not_lt_zero j hj).elim
      let cons (a : A) (i : Fin n) (h : Prefix (fun _ => A) i) :
          Prefix (fun _ => A) i.succ :=
        fun j => Fin.cases (fun _ => a) (fun t ht => h t (Fin.succ_lt_succ_iff.mp ht)) j
      have fst (a : A) (x : Fin n → A) : restrict (Fin.cons a x) 0 = empty := by
        funext j hj
        exact (Fin.not_lt_zero j hj).elim
      have rest (a : A) (x : Fin n → A) (i : Fin n) :
          restrict (Fin.cons a x) i.succ = cons a i (restrict x i) := by
        funext j hj
        cases j using Fin.cases <;> simp [cons, restrict]
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp, Fintype.sum_prod_type,
        Fin.prod_univ_succ c]
      calc
        _ = ∑ a, F 0 empty a * ∑ x : Fin n → A,
            ∏ i, F i.succ (cons a i (restrict x i)) (x i) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, fst, rest, Fin.cons_zero, Fin.cons_succ]
        _ ≤ ∑ a, F 0 empty a * ∏ i : Fin n, c i.succ := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (nonneg _ _ _)
          exact ih (fun i h => F i.succ (cons a i h)) (fun i => c i.succ)
            (fun i => hc i.succ) (fun _ _ => nonneg _ _) (fun _ _ => row _ _)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (row _ _) (Finset.prod_nonneg fun _ _ => hc _)

end SublogLookahead.Foundations.Probability
