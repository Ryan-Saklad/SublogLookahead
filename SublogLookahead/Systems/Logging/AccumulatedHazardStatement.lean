module

public import SublogLookahead.Foundations.Probability.Coupling
public import Mathlib.Analysis.SpecialFunctions.Exp
public import SublogLookahead.Foundations.Probability.RefiningObservation

@[expose] public section

/-! Accumulated predictable hazards in a finite process. -/

namespace SublogLookahead.Systems.Logging

open Foundations.Probability
open scoped Classical

universe u v

/-- When the conditional probability of passing test i is at most one minus
its predictable charge, the mean exponential of the cumulative charge on
surviving paths is at most one. Passing all tests with cumulative charge
at least t therefore has probability at most exp(−t). The bound on each
observation fiber also covers histories of zero mass. -/
def AccumulatedHazardBound : Prop :=
  ∀ {Ω : Type u} [Fintype Ω] {Obs : ℕ → Type v} {n : ℕ} {p : Ω → ℝ}, IsProbVec p →
    ∀ (observe : (i : ℕ) → Ω → Obs i),
    (Foundations.Probability.IsRefiningObservation observe) →
    ∀ (pass : Fin n → Ω → Prop) (charge : Fin n → Ω → ℝ),
    (∀ i u v, observe (i.val + 1) u = observe (i.val + 1) v → (pass i u ↔ pass i v)) →
    (∀ i u v, observe i.val u = observe i.val v → charge i u = charge i v) →
    (∀ i u, eventMass p {v | observe i.val v = observe i.val u ∧ pass i v} ≤
      (1 - charge i u) * eventMass p {v | observe i.val v = observe i.val u}) →
    (∑ u, p u * (if ∀ i, pass i u then Real.exp (∑ i, charge i u) else 0)) ≤ 1 ∧
    ∀ t : ℝ, eventMass p {u | (∀ i, pass i u) ∧ t ≤ ∑ i, charge i u} ≤ Real.exp (-t)

end SublogLookahead.Systems.Logging
