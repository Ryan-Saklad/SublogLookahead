module

public import SublogLookahead.Systems.Logging.AccumulatedHazard
public import SublogLookahead.Systems.Logging.PredictableCountConcentration
public import SublogLookahead.Foundations.Probability.RefiningObservation

@[expose] public section

/-! # Block success from prediction mistakes and conditional overlap -/

namespace SublogLookahead.Systems.Logging

open Finset
open SublogLookahead.Foundations.Probability (IsProbVec eventMass eventMass_def)
open scoped Classical

/-- If passing the next test has conditional probability at most one minus
`c` times its prediction-mistake risk, block success is controlled by the
probability of few mistakes, the count concentration tail, and the
exponential survival bound. -/
theorem blockwise_pass_probability_le
    {Ω : Type*} [Fintype Ω] {Obs : ℕ → Type*} {n : ℕ}
    (p : Ω → ℝ) (hp : IsProbVec p) (observe : (i : ℕ) → Ω → Obs i)
    (refines : Foundations.Probability.IsRefiningObservation observe)
    (occurs pass : Fin n → Ω → Prop) (risk : Fin n → Ω → ℝ)
    (occursPast : ∀ i u v, observe (i.val + 1) u = observe (i.val + 1) v → (occurs i u ↔ occurs i v))
    (passPast : ∀ i u v, observe (i.val + 1) u = observe (i.val + 1) v → (pass i u ↔ pass i v))
    (riskPast : ∀ i u v, observe i.val u = observe i.val v → risk i u = risk i v)
    (bounds : ∀ i u, risk i u ∈ Set.Icc (0 : ℝ) 1)
    (cond : ∀ i u, risk i u * eventMass p {v | observe i.val v = observe i.val u} =
      eventMass p {v | observe i.val v = observe i.val u ∧ occurs i v})
    {c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t)
    (hazard : ∀ i u, eventMass p {v | observe i.val v = observe i.val u ∧ pass i v} ≤
      (1 - c * risk i u) * eventMass p {v | observe i.val v = observe i.val u}) :
    eventMass p {u | ∀ i, pass i u} ≤
      eventMass p {u | ((univ.filter fun i => occurs i u).card : ℝ) < t} +
        (n : ℝ) / (t / 2)^2 + Real.exp (-(c * (t / 2))) := by
  let count (u : Ω) : ℝ := (univ.filter fun i => occurs i u).card
  let few (u : Ω) := count u < t
  let surprise (u : Ω) := t / 2 ≤ count u - ∑ i, risk i u
  let expensive (u : Ω) := (∀ i, pass i u) ∧ c * (t / 2) ≤ ∑ i, c * risk i u
  have cover (u : Ω) (hall : ∀ i, pass i u) : few u ∨ surprise u ∨ expensive u := by
    by_cases h : few u
    · exact Or.inl h
    right
    by_cases hsum : ∑ i, risk i u < t / 2
    · left
      change t / 2 ≤ count u - ∑ i, risk i u
      have hl : t ≤ count u := le_of_not_gt h
      linarith
    · right
      refine ⟨hall, ?_⟩
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt hsum) hc
  have covered : eventMass p {u | ∀ i, pass i u} ≤
      eventMass p {u | few u} + eventMass p {u | surprise u} + eventMass p {u | expensive u} := by
    rw [eventMass_def, eventMass_def, eventMass_def, eventMass_def, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    change (if ∀ i, pass i u then p u else 0) ≤
      (if few u then p u else 0) + (if surprise u then p u else 0) + (if expensive u then p u else 0)
    have nonneg (s : Prop) [Decidable s] : 0 ≤ (if s then p u else 0) :=
      by split <;> simp [hp.nonneg u]
    have hf := nonneg (few u)
    have hs := nonneg (surprise u)
    have he := nonneg (expensive u)
    by_cases alive : ∀ i, pass i u
    · rw [ite_eq_left alive]
      rcases cover u alive with h | h | h <;> rw [ite_eq_left h] <;> linarith
    · rw [ite_eq_right alive]
      exact add_nonneg (add_nonneg hf hs) he
  have conc := predictableCountConcentration p hp observe refines occurs risk
    occursPast riskPast bounds cond (half_pos ht)
  have surv := (accumulated_hazard_survival hp observe refines pass (fun i u => c * risk i u)
    passPast (fun i u v huv => congrArg (c * ·) (riskPast i u v huv)) hazard).2 (c * (t / 2))
  exact covered.trans (add_le_add (add_le_add le_rfl conc) surv)

end SublogLookahead.Systems.Logging
