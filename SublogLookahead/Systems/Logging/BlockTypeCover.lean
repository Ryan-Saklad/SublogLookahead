module

public import SublogLookahead.Systems.Logging.BlockTypePadding
public import SublogLookahead.InformationTheory.SourceCoding.FiniteTemplateCover
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

/-! Proper colorings of exact empirical types by coordinate permutation covers. -/

namespace SublogLookahead.Systems.Logging

open Finset MeasureTheory
open InformationTheory.SourceCoding (exists_finite_template_cover_of_regular_incidence)

/-- The words with the same count of each symbol as a reference word. -/
def blockTypeClass {X : Type*} {n : ℕ} (reference : Fin n → X) : Set (Fin n → X) :=
  {w | ∀ a, blockSymbolCount w a = blockSymbolCount reference a}

/-- `blockTypeClass` is the shared type class of the method of types. -/
theorem blockTypeClass_eq_typeClass {X : Type*} {n : ℕ} (reference : Fin n → X) :
    blockTypeClass reference = SublogLookahead.Foundations.Probability.typeClass reference := rfl

/-- Coordinate permutations preserve every empirical symbol count. -/
theorem blockSymbolCount_coordPerm {X : Type*} {n : ℕ} (u : Fin n → X) (σ : Equiv.Perm (Fin n)) (a : X) :
    blockSymbolCount (u ∘ σ) a = blockSymbolCount u a :=
  SublogLookahead.Foundations.Probability.symbolCount_comp_perm u σ a

/-- A coordinate permutation bijectively reorders words within the same type. -/
def blockTypePerm {X : Type*} {n : ℕ} (reference : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (blockTypeClass reference) where
  toFun w := ⟨w.val ∘ σ, fun a => (blockSymbolCount_coordPerm w.val σ a).trans (w.2 a)⟩
  invFun w := ⟨w.val ∘ σ.symm, fun a => (blockSymbolCount_coordPerm w.val σ.symm a).trans (w.2 a)⟩
  left_inv w := Subtype.ext (funext fun i => by simp)
  right_inv w := Subtype.ext (funext fun i => by simp)

/-- If an exact type has `A > 0` vertices in an independent set, translates
of that set give a proper coloring with at most `⌈(|T|/A)(1+ln |T|)⌉` colors. -/
theorem exists_blockType_coloring_of_packing {X Y : Type*} [Fintype X] [MeasurableSpace X]
    (P : Measure X) (K : X → Y → ℝ) {n : ℕ} (reference : Fin n → X)
    (S : Finset (blockTypeClass reference)) (hs : S.Nonempty)
    (independent : ((finiteChannelBlockConfusability P K n).induce (blockTypeClass reference)).IsIndepSet
      (S : Set (blockTypeClass reference))) :
    Nonempty (((finiteChannelBlockConfusability P K n).induce (blockTypeClass reference)).Coloring
      (Fin ⌈((Nat.card (blockTypeClass reference) : ℝ) / S.card) *
        (1 + Real.log (Nat.card (blockTypeClass reference)))⌉₊)) := by
  classical
  let T := blockTypeClass reference
  let J := Equiv.Perm (Fin n)
  let : Nonempty T := ⟨⟨reference, fun _ => rfl⟩⟩
  let covers (w : T) (σ : J) : Prop := blockTypePerm reference σ w ∈ S
  have columns (σ : J) : Nat.card {w // covers w σ} = S.card := by
    let e := Equiv.subtypeEquivOfSubtype (p := fun a : T => a ∈ S) (blockTypePerm reference σ)
    calc
      _ = Nat.card ↥(S : Set T) := Nat.card_congr e
      _ = _ := by simp [Nat.card_eq_fintype_card]
  have rows (u v : T) : Nat.card {σ // covers u σ} = Nat.card {σ // covers v σ} := by
    obtain ⟨σ,hσ⟩ := (equal_symbol_counts_iff_exists_coordPerm u.val v.val).1
      (fun a => (u.2 a).trans (v.2 a).symm)
    have shift (τ : J) : covers u τ ↔ covers v ((Equiv.mulLeft σ) τ) := by
      have same : blockTypePerm reference τ u = blockTypePerm reference (σ*τ) v := by
        apply Subtype.ext
        change (u.val ∘ τ) = v.val ∘ ⇑(σ*τ)
        rw [← hσ]
        rfl
      change (blockTypePerm reference τ u ∈ S) ↔ (blockTypePerm reference (σ*τ) v ∈ S)
      rw [same]
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft σ) shift)
  obtain ⟨book,covered⟩ := exists_finite_template_cover_of_regular_incidence covers hs.card_pos
    columns rows
  choose paint valid using covered
  rw [Nat.card_eq_fintype_card]
  refine ⟨SimpleGraph.Coloring.mk paint ?_⟩
  intro u v edge same
  have hitU := valid u
  have hitV := valid v
  rw [← same] at hitV
  have imageEdge : ((finiteChannelBlockConfusability P K n).induce T).Adj
      (blockTypePerm reference (book (paint u)) u) (blockTypePerm reference (book (paint u)) v) :=
    (finiteChannelBlockConfusability_coordPerm_adj_iff P K _ u.val v.val).2 edge
  exact independent hitU hitV imageEdge.ne imageEdge

end SublogLookahead.Systems.Logging
