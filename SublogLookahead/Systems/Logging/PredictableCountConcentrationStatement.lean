module

public import SublogLookahead.Foundations.Probability.Coupling
public import SublogLookahead.Foundations.Probability.RefiningObservation

@[expose] public section

/-! # Counts and predictable conditional risks -/

namespace SublogLookahead.Systems.Logging

open SublogLookahead.Foundations.Probability (IsProbVec eventMass)
open scoped Classical

universe u v

/-- In a finite process with refining observations, a one-step event is
determined by the next observation. Its risk is determined by the current
observation and matches its conditional probability on every positive-mass
fiber. The probability that the event count exceeds the sum of risks by at
least `z > 0` is at most `n / z²`. -/
def PredictableCountConcentration : Prop :=
  ∀ {Ω : Type u} [Fintype Ω] {Obs : ℕ → Type v} {n : ℕ} (p : Ω → ℝ), IsProbVec p →
    ∀ (observe : (t : ℕ) → Ω → Obs t),
    (Foundations.Probability.IsRefiningObservation observe) →
    ∀ (occurs : Fin n → Ω → Prop) (risk : Fin n → Ω → ℝ),
    (∀ i u v, observe (i.val + 1) u = observe (i.val + 1) v → (occurs i u ↔ occurs i v)) →
    (∀ i u v, observe i.val u = observe i.val v → risk i u = risk i v) →
    (∀ i u, risk i u ∈ Set.Icc (0 : ℝ) 1) →
    (∀ i u, risk i u * eventMass p {v | observe i.val v = observe i.val u} =
      eventMass p {v | observe i.val v = observe i.val u ∧ occurs i v}) →
    ∀ {z : ℝ}, 0 < z →
    eventMass p {u | z ≤ ((Finset.univ.filter fun i => occurs i u).card : ℝ) - ∑ i, risk i u} ≤
      (n : ℝ) / z^2

end SublogLookahead.Systems.Logging
