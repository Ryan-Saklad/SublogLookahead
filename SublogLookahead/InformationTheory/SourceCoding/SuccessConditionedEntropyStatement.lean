module

public import SublogLookahead.Foundations.Divergence.Entropy
public import SublogLookahead.Foundations.Probability.Bridges
public import SublogLookahead.Foundations.Sequence.NoiseTape
public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-! # Entropy of an iid source after successful decoding -/

namespace SublogLookahead.InformationTheory.SourceCoding

open MeasureTheory
open SublogLookahead.Foundations.Divergence (entropy)
open SublogLookahead.Foundations.Probability (IsProbVec)
open SublogLookahead.Foundations.Sequence (tapeLaw)

universe u

/-- Suppose a success event of probability s gives a word law q, so that
s times each conditional word mass is at most its unconditional iid mass.
The entropy of q in nats is at least the iid source entropy less a
variance penalty and the logarithmic cost of the event. Zero-mass letters
are allowed. -/
def SuccessConditionedEntropy : Prop :=
  ∀ {X : Type u} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Measure X) [IsProbabilityMeasure P] {n : ℕ} {s : ℝ} {q : (Fin n → X) → ℝ},
    0 < s → IsProbVec q → (∀ x, s * q x ≤ (tapeLaw P n).real {x}) →
    n * entropy (fun a => P.real {a}) -
      Real.sqrt ((1 - s) * (n * ProbabilityTheory.variance (fun a => -Real.log (P.real {a})) P) / s) -
      Real.log (1 / s) ≤ entropy q

end SublogLookahead.InformationTheory.SourceCoding
