module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! A product weight bound for finite source sets with independent choices at
each prefix. -/

namespace SublogLookahead.InformationTheory.GraphEntropy

open Finset

/-- If the possible extensions of each prefix form an independent set, and each
independent set has total weight at most one, the product weights of the full
words sum to at most one. -/
theorem prefix_branch_weight_le_one {A : Type*} [Fintype A] {n : ℕ} (G : SimpleGraph A)
    (w : A → ℝ) (nonneg : ∀ a, 0 ≤ w a)
    (weight : ∀ T : Finset A, G.IsIndepSet (T : Set A) → ∑ a ∈ T, w a ≤ 1)
    (S : Finset (Fin n → A))
    (branches : ∀ s ∈ S, ∀ t ∈ S, ∀ i : Fin n,
      (∀ j : Fin n, j < i → s j = t j) → ¬ G.Adj (s i) (t i)) :
    ∑ s ∈ S, ∏ i, w (s i) ≤ 1 := by
  classical
  induction n with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.card_le_one.mpr fun s _ t _ => Subsingleton.elim s t)
  | succ n ih =>
      let head (s : Fin (n+1) → A) := s 0
      let H := S.image head
      let fiber (a : A) := S.filter (fun s => head s = a)
      let rest (s : Fin (n+1) → A) (i : Fin n) := s i.succ
      let tails (a : A) := (fiber a).image rest
      have independent : G.IsIndepSet (H : Set A) := by
        intro a ha b hb _
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
        exact branches s hs t ht 0 (fun j hj => (Fin.not_lt_zero _ hj).elim)
      have tail_bound (a : A) : ∑ s ∈ tails a, ∏ i, w (s i) ≤ 1 := by
        apply ih
        intro s hs t ht i eq
        obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨hs0, ha⟩ := Finset.mem_filter.mp hs'
        obtain ⟨ht0, hb⟩ := Finset.mem_filter.mp ht'
        apply branches s' hs0 t' ht0 i.succ
        intro j hj
        refine Fin.cases ?_ (fun q hq => eq q (Fin.succ_lt_succ_iff.mp hq)) j hj
        exact fun _ => ha.trans hb.symm
      have hinj (a : A) : Set.InjOn rest (fiber a : Set (Fin (n+1) → A)) := by
        intro s hs t ht h
        have ha := (Finset.mem_filter.mp hs).2
        have hb := (Finset.mem_filter.mp ht).2
        funext i
        exact Fin.cases (ha.trans hb.symm) (congrFun h) i
      calc
        _ = ∑ a ∈ H, ∑ s ∈ fiber a, ∏ i, w (s i) :=
          (Finset.sum_fiberwise_of_maps_to (fun s hs => Finset.mem_image_of_mem head hs) _).symm
        _ = ∑ a ∈ H, w a * (∑ s ∈ tails a, ∏ i, w (s i)) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum, Finset.sum_image (hinj a)]
          apply Finset.sum_congr rfl
          intro s hs
          rw [Fin.prod_univ_succ]
          have ha : s 0 = a := (Finset.mem_filter.mp hs).2
          rw [ha]
        _ ≤ ∑ a ∈ H, w a := Finset.sum_le_sum fun a _ =>
          mul_le_of_le_one_right (nonneg a) (tail_bound a)
        _ ≤ 1 := weight H independent

end SublogLookahead.InformationTheory.GraphEntropy
