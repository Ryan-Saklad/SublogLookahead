module

public import SublogLookahead.Systems.Logging.ComplementaryGraphReplayStatement

@[expose] public section

/-! Quantitative lossless strong converse on all sublogarithmic schedules. -/

namespace SublogLookahead.Systems.Logging

open Filter MeasureTheory Foundations.Probability
open scoped Topology

universe u v w

/-- At any fixed gap below complementary graph entropy, success on a
sublogarithmic schedule decays at least as fast as exp(-n^(1-ε)) for
every positive ε. Rates here are in nats. -/
def FiniteSideInformationSublogarithmicSuccess : Prop :=
  ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure X) [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K)
    (d : ℕ → ℕ), Tendsto (fun n : ℕ => (d n : ℝ) / Real.log n) atTop (𝓝 0) →
    ∀ (M : ℕ → Type w) [∀ n, Fintype (M n)] (enc : ∀ n, (Fin n → X) → M n)
      (dec : ∀ n, FiniteSideInformationDecoder n (d n) (M n) X Y) (r : ℝ),
    r < finiteChannelComplementaryGraphEntropy P K →
    (∀ᶠ n : ℕ in atTop, Real.log (Fintype.card (M n)) ≤ (n : ℝ) * r) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      finiteSideInformationBlockSuccess P hK (enc n) (dec n) ≤ Real.exp (-((n:ℝ)^(1-ε)))

end SublogLookahead.Systems.Logging
