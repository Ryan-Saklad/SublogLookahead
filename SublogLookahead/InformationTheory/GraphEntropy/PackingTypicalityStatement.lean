module

public import SublogLookahead.Foundations.Sequence.NoiseTape
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-! # Empirical typicality for graph packing -/

namespace SublogLookahead.InformationTheory.GraphEntropy

open MeasureTheory

/-- Words whose empirical frequency of every letter is within τ of its
source mass. -/
noncomputable def empiricalPackingTypical {A : Type*} [MeasurableSpace A]
    (P : Measure A) (n : ℕ) (τ : ℝ) : Set (Fin n → A) :=
  {w | ∀ a : A, |(∑ i, ({a} : Set A).indicator (1 : A → ℝ) (w i)) / (n : ℝ) - P.real {a}| ≤ τ}

/-- Injectively selected coordinates of an iid tape have an exponentially
small probability of missing the empirical typical set after a fixed
measurable letter projection. -/
def EmpiricalPackingTypicality.{u, v} : Prop :=
  ∀ {U : Type u} {A : Type v} [MeasurableSpace U] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (ν : Measure U) [IsProbabilityMeasure ν]
    (value : U → A), Measurable value →
    ∀ {N n : ℕ} (select : Fin n → Fin N), Function.Injective select → 0 < n →
    ∀ {τ : ℝ}, 0 < τ →
      (Foundations.Sequence.tapeLaw ν N).real
        {w | (fun i => value (w (select i))) ∉ empiricalPackingTypical (ν.map value) n τ} ≤
          2 * (Fintype.card A : ℝ) * Real.exp (-(2 * (n : ℝ) * τ^2))

end SublogLookahead.InformationTheory.GraphEntropy
