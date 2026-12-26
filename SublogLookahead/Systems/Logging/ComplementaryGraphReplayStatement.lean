module

public import SublogLookahead.Systems.Logging.ReplayRateConverseStatement
public import SublogLookahead.Systems.Logging.FiniteSideInformationStatement
public import SublogLookahead.InformationTheory.GraphEntropy.TypicalPackingCapacityStatement

@[expose] public section

namespace SublogLookahead.Systems.Logging

open MeasureTheory Foundations.Divergence Foundations.Probability
open InformationTheory.GraphEntropy

/-- Complementary graph entropy in its probabilistic-capacity form, in nats.
The confusability graph and packing sets use only positive-mass source symbols.
See Koulgi, Tuncel, Regunathan and Rose (2003), equations (11)–(12). -/
noncomputable def finiteChannelComplementaryGraphEntropy {X Y : Type*} [Fintype X] [MeasurableSpace X]
    (P : Measure X) (K : X → Y → ℝ) : ℝ :=
  entropy (fun x => P.real {x}) - typicalPackingCapacity P (finiteChannelBlockConfusability P K)

universe u v w

/-- For an arbitrary finite memoryless channel and source-only message, every
sublogarithmic deadline schedule forces exact replay success to zero at every
rate strictly below complementary graph entropy in its capacity form. -/
def FiniteSideInformationComplementaryStrongConverse : Prop :=
  ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure X) [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K),
    SublogarithmicReplayConverse (X := X)
      (fun n d (M : Type w) => FiniteSideInformationDecoder n d M X Y)
      (fun {_ _ _} enc dec => finiteSideInformationBlockSuccess P hK enc dec)
      (finiteChannelComplementaryGraphEntropy P K)

end SublogLookahead.Systems.Logging
