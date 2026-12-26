module

public import SublogLookahead.Systems.Logging.BlockTypeSymmetry
public import SublogLookahead.InformationTheory.GraphEntropy.TypicalPackingCapacity
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Exact-type packings obtained by concatenating independent words and adding a common suffix. -/

namespace SublogLookahead.Systems.Logging

open Finset MeasureTheory
open InformationTheory.GraphEntropy

/-- The number of occurrences of a symbol in a finite word. -/
noncomputable def blockSymbolCount {X : Type*} {n : ℕ} (w : Fin n → X) (a : X) : ℕ :=
  Nat.card {i // w i = a}

/-- `blockSymbolCount` is the shared symbol count of the method of types. -/
theorem blockSymbolCount_eq_symbolCount {X : Type*} {n : ℕ} (w : Fin n → X) (a : X) :
    blockSymbolCount w a = SublogLookahead.Foundations.Probability.symbolCount w a := rfl

theorem blockSymbolCount_le {X : Type*} {n : ℕ} (w : Fin n → X) (a : X) :
    blockSymbolCount w a ≤ n :=
  (SublogLookahead.Foundations.Probability.symbolCount_le w a).trans_eq (Fintype.card_fin n)

theorem sum_blockSymbolCount {X : Type*} [Fintype X] {n : ℕ} (w : Fin n → X) :
    ∑ a, blockSymbolCount w a = n :=
  (SublogLookahead.Foundations.Probability.sum_symbolCount w).trans (Fintype.card_fin n)

theorem blockSymbolCount_eq_sum {X : Type*} [DecidableEq X] {n : ℕ} (w : Fin n → X)
    (a : X) : blockSymbolCount w a = ∑ i, if w i = a then 1 else 0 := by
  rw [blockSymbolCount_eq_symbolCount, SublogLookahead.Foundations.Probability.symbolCount_eq_card_filter, Finset.card_filter]

theorem blockSymbolCount_append {X : Type*} {n m : ℕ} (u : Fin n → X) (v : Fin m → X) (a : X) :
    blockSymbolCount (Fin.append u v) a = blockSymbolCount u a + blockSymbolCount v a := by
  classical
  simp only [blockSymbolCount_eq_sum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- The empirical typicality condition written in integer symbol counts. -/
theorem mem_empiricalPackingTypical_iff_blockSymbolCount {X : Type*} [MeasurableSpace X]
    (P : Measure X) {n : ℕ} (w : Fin n → X) (τ : ℝ) :
    w ∈ empiricalPackingTypical P n τ ↔
      ∀ a, |(blockSymbolCount w a : ℝ)/(n : ℝ) - P.real {a}| ≤ τ := by
  classical
  have sum_count (a : X) :
      (∑ i, ({a} : Set X).indicator (1 : X → ℝ) (w i)) = (blockSymbolCount w a : ℝ) := by
    rw [blockSymbolCount_eq_sum, Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    by_cases h : w i = a <;> simp [Set.indicator, h]
  simp only [empiricalPackingTypical, Set.mem_ofPred_eq, sum_count]

/-- Some exact type contains at least a `(k+1)^{-card X}` fraction of any
nonempty set of length-`k` words. -/
theorem exists_same_type_subpacking {X : Type*} [Fintype X] {k : ℕ}
    (S : Finset (Fin k → X)) (hS : S.Nonempty) :
    ∃ (reference : Fin k → X) (T : Finset (Fin k → X)), reference ∈ T ∧ T ⊆ S ∧
      S.card ≤ T.card * (k+1)^Fintype.card X ∧
      ∀ w ∈ T, ∀ a, blockSymbolCount w a = blockSymbolCount reference a := by
  classical
  let type (w : Fin k → X) (a : X) : Fin (k+1) :=
    ⟨blockSymbolCount w a, Nat.lt_succ_of_le (blockSymbolCount_le w a)⟩
  obtain ⟨q,maximal⟩ := Finite.exists_max (fun q : X → Fin (k+1) => (S.filter (fun w => type w = q)).card)
  let T := S.filter (fun w => type w = q)
  have card : S.card ≤ T.card * (k+1)^Fintype.card X := by
    have h := card_le_mul_card_image_of_maps_to
      (t := (univ : Finset (X → Fin (k+1)))) (f := type) (s := S)
      (fun _ _ => mem_univ _) T.card (fun u _ => maximal u)
    simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using h
  have pos : T.Nonempty := by
    by_contra! empty
    rw [empty, card_empty, zero_mul] at card
    exact (Nat.not_lt_of_ge card) hS.card_pos
  obtain ⟨reference,hr⟩ := pos
  refine ⟨reference,T,hr,filter_subset _ _, card, ?_⟩
  intro w hw a
  have eq : type w = type reference := ((mem_filter.1 hw).2).trans (mem_filter.1 hr).2.symm
  exact congrArg Fin.val (congrFun eq a)

/-- A nonnegative integer count vector with total `n` is realized by a word of length `n`. -/
theorem exists_blockWord_of_counts {X : Type*} [Fintype X] {n : ℕ} (counts : X → ℕ)
    (ht : ∑ a, counts a = n) :
    ∃ w : Fin n → X, ∀ a, blockSymbolCount w a = counts a := by
  classical
  let enumerate : (Σ a, Fin (counts a)) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simpa only [Fintype.card_sigma, Fintype.card_fin] using ht)
  let w (i : Fin n) : X := (enumerate.symm i).1
  refine ⟨w, fun a => ?_⟩
  let pick : {z : Σ a, Fin (counts a) // z.1 = a} ≃ Fin (counts a) :=
    { toFun := fun z => z.2 ▸ z.1.2
      invFun := fun j => ⟨⟨a,j⟩,rfl⟩
      left_inv := by rintro ⟨⟨x,j⟩,h⟩; cases h; rfl
      right_inv := fun _ => rfl }
  change Nat.card {i // w i = a} = counts a
  rw [Nat.card_congr ((Equiv.subtypeEquivOfSubtype (p := fun z : Σ x, Fin (counts x) => z.1 = a)
    enumerate.symm).trans pick), Nat.card_fin]

private def flattenBlocks {X : Type*} {b k : ℕ} (v : Fin b → Fin k → X) : Fin (b*k) → X :=
  fun i => v (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

private theorem blockSymbolCount_flatten {X : Type*} {b k : ℕ} (v : Fin b → Fin k → X) (a : X) :
    blockSymbolCount (flattenBlocks v) a = ∑ j, blockSymbolCount (v j) a := by
  classical
  simp only [blockSymbolCount_eq_sum]
  rw [← (finProdFinEquiv : Fin b × Fin k ≃ Fin (b*k)).sum_comp (fun i =>
    if flattenBlocks v i = a then (1:ℕ) else 0), Fintype.sum_prod_type]
  simp only [flattenBlocks, Equiv.symm_apply_apply]

/-- Each tuple of independent seed words gives a distinct target-type word.
A common suffix fills the componentwise count deficit. The resulting words
are still an independent set of the supported channel block graph. -/
theorem exists_blockPacking_of_type_padding {X Y : Type*} [Fintype X] [MeasurableSpace X]
    (P : Measure X) (K : X → Y → ℝ) {b k r : ℕ} (S : Finset (Fin k → X))
    (independent : (finiteChannelBlockConfusability P K k).IsIndepSet (S : Set _))
    (source target : X → ℕ) (sourceTotal : ∑ a, source a = k)
    (sourceCounts : ∀ w ∈ S, ∀ a, blockSymbolCount w a = source a)
    (targetTotal : ∑ a, target a = b*k+r) (room : ∀ a, b*source a ≤ target a) :
    ∃ T : Finset (Fin (b*k+r) → X), T.card = S.card^b ∧
      (∀ w ∈ T, ∀ a, blockSymbolCount w a = target a) ∧
      (finiteChannelBlockConfusability P K (b*k+r)).IsIndepSet (T : Set _) := by
  classical
  have total : ∑ a, (target a - b*source a) = r := by
    have sourceSum : ∑ a, b*source a = b*k := by rw [← Finset.mul_sum, sourceTotal]
    have h : (∑ a, (target a - b*source a)) + b*k = b*k+r := by
      rw [← sourceSum, ← Finset.sum_add_distrib]
      calc
        _ = ∑ a, target a := sum_congr rfl fun a _ => Nat.sub_add_cancel (room a)
        _ = _ := targetTotal.trans (congrArg (· + r) sourceSum.symm)
    omega
  obtain ⟨suffix, suffixCount⟩ := exists_blockWord_of_counts (fun a => target a - b*source a) total
  let pad (v : Fin b → ↥(S : Set (Fin k → X))) : Fin (b*k+r) → X :=
    Fin.append (flattenBlocks (fun i => (v i).1)) suffix
  have read (v : Fin b → ↥(S : Set (Fin k → X))) (j : Fin b) (i : Fin k) :
      pad v ((finProdFinEquiv (j,i)).castAdd r) = (v j).1 i := by
    simp only [pad, Fin.append_left, flattenBlocks, Equiv.symm_apply_apply]
  have count (v : Fin b → ↥(S : Set (Fin k → X))) (a : X) :
      blockSymbolCount (pad v) a = target a := by
    change blockSymbolCount (Fin.append (flattenBlocks (fun i => (v i).1)) suffix) a = target a
    rw [blockSymbolCount_append, blockSymbolCount_flatten, suffixCount]
    simp only [fun (j : Fin b) => sourceCounts (v j).1 (v j).2 a, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact Nat.add_sub_of_le (room a)
  have injective : Function.Injective pad := by
    intro v w equal
    funext j
    apply Subtype.ext
    funext i
    simpa only [read] using congrFun equal ((finProdFinEquiv (j,i)).castAdd r)
  refine ⟨univ.image pad, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ injective, card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  · intro w hw a
    obtain ⟨v,_,rfl⟩ := mem_image.1 hw
    exact count v a
  · intro u hu v hv different edge
    obtain ⟨p,_,rfl⟩ := mem_image.1 hu
    obtain ⟨q,_,rfl⟩ := mem_image.1 hv
    apply different
    congr 1
    funext j
    apply Subtype.ext
    by_contra! distinct
    apply independent (p j).2 (q j).2 distinct
    refine ⟨distinct, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · simpa only [read] using edge.2.1 ((finProdFinEquiv (j,i)).castAdd r)
    · simpa only [read] using edge.2.2.1 ((finProdFinEquiv (j,i)).castAdd r)
    · simpa only [read] using edge.2.2.2 ((finProdFinEquiv (j,i)).castAdd r)

end SublogLookahead.Systems.Logging
