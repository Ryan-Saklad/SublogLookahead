module

public import SublogLookahead.Systems.Logging.FiniteSideInformationStatement
public import SublogLookahead.InformationTheory.GraphEntropy.TypicalPackingCapacityStatement
public import SublogLookahead.Foundations.Probability.MassOverlapStatement
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

namespace SublogLookahead.Systems.Logging

open MeasureTheory Foundations.Divergence Foundations.Probability
open InformationTheory.GraphEntropy
open scoped ProbabilityTheory

universe u v w

/-- A finite replay code with positive whole-word success obeys the source entropy bound
from packing empirical typical words in its early blocks. The graph can include any pair
with a common possible output at every early coordinate. All rates are in nats. -/
def FiniteSideInformationPackingConverse : Prop :=
  ∀ {X : Type u} {Y : Type v} {M : Type w} [Fintype X] [Fintype Y] [Fintype M]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure X) [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K)
    {n e d : ℕ}, 0 < e →
    ∀ (enc : (Fin n → X) → M) (dec : FiniteSideInformationDecoder n d M X Y)
    (G : SimpleGraph (Fin e → X)),
    (∀ {z z'}, G.Adj z z' → ∀ i, ∃ y, 0 < K (z i) y ∧ 0 < K (z' i) y) →
    ∀ {β τ : ℝ}, 0 < β → 0 < τ →
    (∀ x x', (∃ y, 0 < K x y ∧ 0 < K x' y) → β ≤ massOverlap (K x) (K x')) →
    ∀ {A : ℕ}, 1 ≤ A →
    (∀ S : Finset (Fin e → X), (S : Set _) ⊆ supportedEmpiricalPackingTypical P e τ →
      G.IsIndepSet (S : Set _) → S.card ≤ A) →
    let σ := finiteSideInformationBlockSuccess P hK enc dec
    0 < σ →
    let B := (n / (e + d) : ℕ)
    let t := n % (e + d)
    let L := Real.log (Fintype.card X)
    let V := ProbabilityTheory.variance (fun x => -Real.log (P.real {x})) P
    let a := 2 * (Fintype.card X : ℝ) * Real.exp (-(2 * (e : ℝ) * τ^2))
    n * entropy (fun x => P.real {x}) ≤
      Real.log (Fintype.card M) + (B * (Real.log 2 + Real.log A)) +
      (B * d + t) * L + e * L * (B * a / σ) +
      (1 + max 1 (2 * e * L / β^e)) * Real.log (1 / σ) +
      Real.sqrt (n * V / σ)

end SublogLookahead.Systems.Logging
