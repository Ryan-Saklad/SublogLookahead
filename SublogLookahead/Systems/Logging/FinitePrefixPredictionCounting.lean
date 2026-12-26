module

public import SublogLookahead.Foundations.Execution.Program
public import Mathlib.Tactic

@[expose] public section

/-! # Finite-alphabet Hamming volume for causal predictions

Permuting each predicted symbol to a fixed reference symbol encodes a word
injectively given its message. The nonreference coordinates of the record
are exactly the prediction mistakes.
-/

namespace SublogLookahead.Systems.Logging

open Finset
open SublogLookahead.Foundations.Execution (Prefix restrict)
open scoped Classical

variable {X M : Type*} [Fintype X] [DecidableEq X] [Fintype M] {n : ℕ}

/-- The mistake generating function of any message-and-prefix predictor is
bounded by its message count times the q-ary Hamming weight enumerator. -/
theorem finite_prefix_prediction_weight_sum_le (anchor : X)
    (enc : (Fin n → X) → M) (predict : M → (i : Fin n) → Prefix (fun _ : Fin n => X) i → X)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ s : Fin n → X, ∏ i, if predict (enc s) i (restrict s i) ≠ s i then t else 1) ≤
      (Fintype.card M : ℝ) * (1 + (Fintype.card X - 1 : ℕ) * t)^n := by
  let record (s : Fin n → X) (i : Fin n) := Equiv.swap (predict (enc s) i (restrict s i)) anchor (s i)
  let pack (s : Fin n → X) := (enc s, record s)
  have injective : Function.Injective pack := by
    intro a b he
    have hm : enc a = enc b := congrArg Prod.fst he
    have hr : record a = record b := congrArg Prod.snd he
    have agrees (k : ℕ) : ∀ i : Fin n, i.val < k → a i = b i := by
      induction k with
      | zero => exact fun i hi => (Nat.not_lt_zero _ hi).elim
      | succ k ih =>
        intro i hi
        by_cases hik : i.val < k
        · exact ih i hik
        have hp : restrict a i = restrict b i := by
          funext j hj
          exact ih j (by omega)
        have h := congrFun hr i
        change Equiv.swap (predict (enc a) i (restrict a i)) anchor (a i) = _ at h
        rw [hm, hp] at h
        exact (Equiv.swap _ anchor).injective h
    exact funext fun i => agrees n i i.isLt
  let w (z : Fin n → X) : ℝ := ∏ i, if z i ≠ anchor then t else 1
  have symbol (x : X) (y : X) : Equiv.swap y anchor x ≠ anchor ↔ y ≠ x := by
    rw [ne_eq, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right, eq_comm]
  have W (s : Fin n → X) : w (record s) =
      ∏ i, if predict (enc s) i (restrict s i) ≠ s i then t else 1 := by
    simp only [w, record, symbol]
  have one : (∑ y : X, if y ≠ anchor then t else 1) = 1 + (Fintype.card X - 1 : ℕ) * t := by
    rw [← sum_erase_add _ _ (mem_univ anchor)]
    have rem : (∑ y ∈ univ.erase anchor, if y ≠ anchor then t else 1) =
        ∑ _y ∈ univ.erase anchor, t := by
      exact sum_congr rfl fun y hy => ite_eq_left (ne_of_mem_erase hy)
    rw [rem]
    simp [add_comm]
  have total : (∑ z, w z) = (1 + (Fintype.card X - 1 : ℕ) * t)^n := by
    simp only [w]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (x : X) => if x ≠ anchor then t else 1)]
    simp only [one, prod_const, card_univ, Fintype.card_fin]
  calc
    _ = ∑ s, w (record s) := by simp only [W]
    _ = ∑ v ∈ univ.image pack, w v.2 := by rw [sum_image injective.injOn]
    _ ≤ ∑ v : M × (Fin n → X), w v.2 := sum_le_univ_sum_of_nonneg fun _ =>
      prod_nonneg fun _ _ => by split <;> positivity
    _ = _ := by rw [Fintype.sum_prod_type]; simp [total]

/-- A q-ary Hamming-volume bound for words with fewer than a prescribed
number of prediction mistakes. -/
theorem finite_prefix_prediction_small_error_card_le (anchor : X)
    (enc : (Fin n → X) → M) (predict : M → (i : Fin n) → Prefix (fun _ : Fin n => X) i → X)
    (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    ((univ.filter fun s : Fin n → X =>
      (univ.filter fun i => predict (enc s) i (restrict s i) ≠ s i).card < k).card : ℝ) * t^k ≤
      (Fintype.card M : ℝ) * (1 + (Fintype.card X - 1 : ℕ) * t)^n := by
  let bad (s : Fin n → X) (i : Fin n) := predict (enc s) i (restrict s i) ≠ s i
  let few := univ.filter fun s => (univ.filter (bad s)).card < k
  change (few.card : ℝ) * t^k ≤ _
  calc
    _ = ∑ _s ∈ few, t^k := by simp
    _ ≤ ∑ s ∈ few, ∏ i, if bad s i then t else 1 := by
      apply sum_le_sum
      intro s hs
      rw [← prod_filter]
      simp only [prod_const]
      exact pow_le_pow_of_le_one ht ht₁ (mem_filter.mp hs).2.le
    _ ≤ ∑ s, ∏ i, if bad s i then t else 1 :=
      sum_le_univ_sum_of_nonneg fun _ => prod_nonneg fun _ _ => by split <;> positivity
    _ ≤ _ := finite_prefix_prediction_weight_sum_le anchor enc predict t ht

end SublogLookahead.Systems.Logging
