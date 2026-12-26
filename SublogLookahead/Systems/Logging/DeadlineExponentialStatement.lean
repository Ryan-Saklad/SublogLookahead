module

public import SublogLookahead.Systems.Logging.FiniteSideInformationStatement
public import SublogLookahead.Foundations.Probability.MassOverlap

@[expose] public section

/-! Whole-word success at a gap below the operational rate for the current delay. -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Foundations.Probability

universe u v w

/-- For a bound on the supported alphabet size and a fixed rate gap in nats, one
positive constant works for every i.i.d. source law, finite side channel,
lookahead, block length and code.
At the current lookahead d, a rate below the fixed-lookahead infimum by the
given gap forces success at most twice the exponential of `-c n β^(d+1)/(d+1)`,
where β lower-bounds every positive overlap of supported channel rows.
The factor `log 2` converts the operational rate from bits to nats. -/
def FiniteSideInformationDeadlineExponentialConverse : Prop :=
  ∀ (N : ℕ) {gap : ℝ}, 0 < gap →
    ∃ c : ℝ, 0 < c ∧
      ∀ {X : Type u} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
        (P : Measure X) [IsProbabilityMeasure P], Nat.card {x : X // 0 < P.real {x}} ≤ N →
      ∀ {Y : Type v} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
        {K : X → Y → ℝ} (hK : IsRowStochastic K) {β : ℝ}, 0 < β → β ≤ 1 →
        (∀ x x', 0 < P.real {x} → 0 < P.real {x'} →
          (∃ y, 0 < K x y ∧ 0 < K x' y) → β ≤ massOverlap (K x) (K x')) →
        ∀ {n d : ℕ} {M : Type w} [Fintype M]
          (enc : (Fin n → X) → M) (dec : FiniteSideInformationDecoder n d M X Y),
          Real.log (Fintype.card M) ≤
            n * (Real.log 2 * finiteSideInformationFixedLookaheadRate P hK d - gap) →
          finiteSideInformationBlockSuccess P hK enc dec ≤
            2 * Real.exp (-c * n * β^(d+1) / (d+1 : ℝ))

end SublogLookahead.Systems.Logging
