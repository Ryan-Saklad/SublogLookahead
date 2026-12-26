module

public import SublogLookahead.Systems.Logging.FiniteSideInformationStatement

@[expose] public section

/-! Reliable whole-word replay rates for length-dependent side-information deadlines. -/

namespace SublogLookahead.Systems.Logging

open Filter MeasureTheory Foundations.Probability
open scoped Topology

variable {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] (P : Measure X) {K : X → Y → ℝ} (hK : IsRowStochastic K)

/-- A rate in bits per source symbol is achievable with the prescribed schedule if
finite source messages meet the eventual rate and whole-word success tends to one. -/
def FiniteSideInformationScheduledRateAchievable (d : ℕ → ℕ) (R : ℝ) : Prop :=
  ∃ size : ℕ → ℕ, ∃ enc : ∀ n, (Fin n → X) → Fin (size n),
    ∃ dec : ∀ n, FiniteSideInformationDecoder n (d n) (Fin (size n)) X Y,
      (∀ᶠ n : ℕ in atTop, (size n : ℝ) ≤ (2 : ℝ)^((n : ℝ)*R)) ∧
      Tendsto (fun n => finiteSideInformationBlockSuccess P hK (enc n) (dec n)) atTop (𝓝 1)

/-- The infimum of achievable rates for the prescribed deadline schedule, in bits. -/
noncomputable def finiteSideInformationScheduledRate (d : ℕ → ℕ) : ℝ :=
  sInf {R | FiniteSideInformationScheduledRateAchievable P hK d R}

/-- The same interval bounds the operational infimum on every diverging sublogarithmic schedule. -/
def FiniteSideInformationDivergingSublogarithmicBounds (lower upper : ℝ) : Prop :=
  ∀ d : ℕ → ℕ, Tendsto d atTop atTop →
    Tendsto (fun n : ℕ => (d n : ℝ) / Real.log n) atTop (𝓝 0) →
    lower ≤ finiteSideInformationScheduledRate P hK d ∧
    finiteSideInformationScheduledRate P hK d ≤ upper

/-- A rate is the operational infimum for every diverging sublogarithmic schedule. -/
def FiniteSideInformationDivergingSublogarithmicRate (R : ℝ) : Prop :=
  ∀ d : ℕ → ℕ, Tendsto d atTop atTop →
    Tendsto (fun n : ℕ => (d n : ℝ) / Real.log n) atTop (𝓝 0) →
    finiteSideInformationScheduledRate P hK d = R

end SublogLookahead.Systems.Logging
