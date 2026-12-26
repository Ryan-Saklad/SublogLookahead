module

public import SublogLookahead.Foundations.Divergence.Entropy
public import SublogLookahead.Foundations.Probability.Coupling
public import SublogLookahead.Foundations.Probability.Vector

@[expose] public section

/-! # A source color for two nonconfusable inputs -/

namespace SublogLookahead.InformationTheory.GraphEntropy

open Foundations.Divergence Foundations.Probability

/-- If distinct positive-mass inputs cannot share any possible side-channel output,
a finite color alphabet has strictly smaller entropy and recovers the source symbol
using only its color and the current side output. -/
def NonconfusableColor : Prop :=
  ∀ {X Y : Type*} [Fintype X] [DecidableEq X] {p : X → ℝ}, IsProbVec p →
    (K : X → Y → ℝ) → ∀ {a b : X}, a ≠ b → 0 < p a → 0 < p b →
    (∀ y, 0 < K a y → ¬ 0 < K b y) →
    ∃ (color : X → X) (decode : X → Y → X),
      IsProbVec (pushMass color p) ∧ entropyBits (pushMass color p) < entropyBits p ∧
      (∀ x y, 0 < K x y → decode (color x) y = x)

end SublogLookahead.InformationTheory.GraphEntropy
