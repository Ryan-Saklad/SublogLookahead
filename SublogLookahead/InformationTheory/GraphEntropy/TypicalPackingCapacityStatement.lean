module

public import SublogLookahead.InformationTheory.GraphEntropy.PackingTypicalityStatement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

/-! The typical independent-set capacity of finite block graphs. -/

namespace SublogLookahead.InformationTheory.GraphEntropy

open MeasureTheory Filter

/-- Empirically typical words using only positive-mass source symbols. -/
noncomputable def supportedEmpiricalPackingTypical {X : Type*} [MeasurableSpace X]
    (P : Measure X) (e : ℕ) (τ : ℝ) : Set (Fin e → X) :=
  empiricalPackingTypical P e τ ∩ {z | ∀ i, 0 < P.real {z i}}

/-- The largest independent subset of the supported typical words, with a floor of one
so that its logarithm also covers empty typical sets. -/
noncomputable def typicalPackingSize {X : Type*} [MeasurableSpace X]
    (P : Measure X) {e : ℕ} (G : SimpleGraph (Fin e → X)) (τ : ℝ) : ℕ :=
  max 1 (G.induce (supportedEmpiricalPackingTypical P e τ)).indepNum

/-- The infimum of asymptotic upper bounds on the typical independent-set exponent,
over positive empirical tolerances. For strong products this is probabilistic graph
capacity. The bounds and logarithms are in nats. -/
noncomputable def typicalPackingCapacity {X : Type*} [MeasurableSpace X]
    (P : Measure X) (G : (e : ℕ) → SimpleGraph (Fin e → X)) : ℝ :=
  sInf {C : ℝ | ∃ τ : ℝ, 0 < τ ∧
    ∀ᶠ e : ℕ in atTop, Real.log (typicalPackingSize P (G e) τ) ≤ (e : ℝ) * C}

end SublogLookahead.InformationTheory.GraphEntropy
