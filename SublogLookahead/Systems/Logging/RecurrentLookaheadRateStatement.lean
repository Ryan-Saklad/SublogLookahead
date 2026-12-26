module

public import SublogLookahead.Systems.Logging.DivergingLookaheadRateStatement

@[expose] public section

/-! Arbitrary schedules with a finite lower limit of the lookahead. -/

namespace SublogLookahead.Systems.Logging

open Filter MeasureTheory Foundations.Probability

/-- If the deadline schedule is eventually at least d₀ and returns to d₀
infinitely often, its reliable rate is exactly the fixed-d₀ rate. -/
def FiniteSideInformationRecurrentLookaheadRate : Prop :=
  ∀ {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure X) [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K)
    (d : ℕ → ℕ) (d₀ : ℕ),
    (∀ᶠ n in atTop, d₀ ≤ d n) → (∃ᶠ n in atTop, d n = d₀) →
    finiteSideInformationScheduledRate P hK d = finiteSideInformationFixedLookaheadRate P hK d₀

end SublogLookahead.Systems.Logging
