module

public import SublogLookahead.Foundations.Probability.Coupling
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! The common mass of finite vectors and the testing bound for product laws. -/

namespace SublogLookahead.Foundations.Probability

/-- The mass common to two finite vectors, given by their pointwise minima. -/
noncomputable def massOverlap {Y : Type*} [Fintype Y] (p q : Y → ℝ) : ℝ :=
  ∑ y, min (p y) (q y)

universe u v w

/-- The overlap of two finite product laws is at least the product of their
coordinate overlaps. The finite alphabets may vary by coordinate. -/
def FiniteProductOverlapBound : Prop :=
  ∀ {I : Type u} {Y : I → Type v} [Fintype I] [DecidableEq I] [∀ i, Fintype (Y i)]
    {p q : ∀ i, Y i → ℝ}, (∀ i y, 0 ≤ p i y) → (∀ i y, 0 ≤ q i y) →
    (∏ i, massOverlap (p i) (q i)) ≤
      massOverlap (fun y : ∀ i, Y i => ∏ i, p i (y i)) (fun y => ∏ i, q i (y i))

/-- When two product laws have different target labels, the sum of their
error masses under any decoder is at least the product of coordinate overlaps. -/
def FiniteProductTestingBound : Prop :=
  ∀ {I : Type u} {Y : I → Type v} {A : Type w}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (Y i)]
    {p q : ∀ i, Y i → ℝ}, (∀ i y, 0 ≤ p i y) → (∀ i y, 0 ≤ q i y) →
    ∀ {a b : A}, a ≠ b → ∀ decode : (∀ i, Y i) → A,
    (∏ i, massOverlap (p i) (q i)) ≤
      eventMass (fun y : ∀ i, Y i => ∏ i, p i (y i)) {y | decode y ≠ a} +
      eventMass (fun y : ∀ i, Y i => ∏ i, q i (y i)) {y | decode y ≠ b}

end SublogLookahead.Foundations.Probability
