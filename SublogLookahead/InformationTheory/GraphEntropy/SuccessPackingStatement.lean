module

public import SublogLookahead.Foundations.Divergence.Entropy
public import SublogLookahead.Foundations.Divergence.KL
public import SublogLookahead.Foundations.Probability.MassOverlapStatement
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

namespace SublogLookahead.InformationTheory.GraphEntropy

open Foundations.Divergence Foundations.Probability
open scoped BigOperators

/-- The posterior entropy of a successful decoder is controlled by the largest independent
subset of the typical words, the atypical probability, and the mean KL cost of changing
the output rows to make decoding exact. All logarithms are natural. -/
def SuccessPackingEntropy : Prop :=
  ∀ {Z Y : Type*} [Fintype Z] [Fintype Y],
    ∀ {w : Z → ℝ}, IsProbVec w →
    ∀ {K Q : Z → Y → ℝ},
    (∀ z, 0 < w z → IsProbVec (K z)) → (∀ z, 0 < w z → IsProbVec (Q z)) →
    ∀ (G : SimpleGraph Z) (decode : Y → Z) (T : Set Z) {A : ℕ}, 1 ≤ A →
    (∀ s : Finset Z, (s : Set Z) ⊆ T → G.IsIndepSet (s : Set Z) → s.card ≤ A) →
    ∀ {η : ℝ}, 0 < η →
    (∀ z z', 0 < w z → 0 < w z' → G.Adj z z' → η ≤ massOverlap (K z) (K z')) →
    (∀ z, 0 < w z → ∀ y, K z y = 0 → Q z y = 0) →
    (∀ z, 0 < w z → ∀ y, decode y ≠ z → Q z y = 0) →
    entropy w ≤ Real.log 2 + Real.log A + Real.log (Fintype.card Z) *
      (eventMass w Tᶜ + 2 * (∑ z, w z * kl (Q z) (K z)) / η)

end SublogLookahead.InformationTheory.GraphEntropy
