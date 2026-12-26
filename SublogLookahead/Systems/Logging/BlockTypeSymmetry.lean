module

public import SublogLookahead.Systems.Logging.FiniteSideInformationStatement
public import Mathlib.Logic.Equiv.Basic
public import SublogLookahead.Foundations.Probability.EmpiricalTypesCore

@[expose] public section

/-! Coordinate permutation symmetry of exact empirical types in channel block graphs. -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory

/-- Two words have the same count of every symbol exactly when they differ by
a permutation of their coordinates. -/
theorem equal_symbol_counts_iff_exists_coordPerm {X : Type*} {n : ℕ} (u v : Fin n → X) :
    (∀ a, Nat.card {i // u i = a} = Nat.card {i // v i = a}) ↔
      ∃ σ : Equiv.Perm (Fin n), v ∘ σ = u :=
  SublogLookahead.Foundations.Probability.mem_typeClass_iff_exists_perm u v

/-- Common coordinate permutations preserve supported block confusability,
even if the source or channel has zero-probability entries. -/
theorem finiteChannelBlockConfusability_coordPerm_adj_iff {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) (K : X → Y → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n)) (u v : Fin n → X) :
    (finiteChannelBlockConfusability P K n).Adj (u ∘ σ) (v ∘ σ) ↔
      (finiteChannelBlockConfusability P K n).Adj u v := by
  constructor
  · rintro ⟨distinct,hu,hv,overlap⟩
    refine ⟨fun h => distinct (congrArg (fun w => w ∘ σ) h), fun i => ?_, fun i => ?_, fun i => ?_⟩
    · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hu (σ.symm i)
    · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hv (σ.symm i)
    · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using overlap (σ.symm i)
  · rintro ⟨distinct,hu,hv,overlap⟩
    refine ⟨fun h => distinct (funext fun i => ?_), fun i => hu (σ i), fun i => hv (σ i),
      fun i => overlap (σ i)⟩
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h (σ.symm i)

/-- A coordinate permutation sends an independent set of blocks to another
independent set of the same empirical types. -/
theorem finiteChannelBlockConfusability_coordPerm_indep {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) (K : X → Y → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    {S : Set (Fin n → X)} (hs : (finiteChannelBlockConfusability P K n).IsIndepSet S) :
    (finiteChannelBlockConfusability P K n).IsIndepSet ((fun w => w ∘ σ) '' S) := by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ hne edge
  exact hs hu hv (fun h => hne (congrArg (fun w => w ∘ σ) h))
    ((finiteChannelBlockConfusability_coordPerm_adj_iff P K σ u v).1 edge)

end SublogLookahead.Systems.Logging
