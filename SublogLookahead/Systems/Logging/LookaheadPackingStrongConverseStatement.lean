module

public import SublogLookahead.Systems.Logging.LookaheadPackingConverseStatement

@[expose] public section

namespace SublogLookahead.Systems.Logging

open MeasureTheory Filter Foundations.Divergence Foundations.Probability
open InformationTheory.GraphEntropy
open scoped Topology

universe u v w

/-- For any sublogarithmic lookahead schedule, whole-word success tends to zero
below source entropy minus any eventual per-symbol bound on typical independent-set
log size, at any fixed positive typicality tolerance. Rates are in nats. -/
def FiniteSideInformationPackingStrongConverse : Prop :=
  ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure X) [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K)
    (G : (e : ℕ) → SimpleGraph (Fin e → X)),
    (∀ e {z z'}, (G e).Adj z z' → ∀ i, ∃ y, 0 < K (z i) y ∧ 0 < K (z' i) y) →
    ∀ {τ C : ℝ}, 0 < τ →
    ∀ (A : ℕ → ℕ),
    (∀ᶠ e : ℕ in atTop, 1 ≤ A e ∧ Real.log (A e : ℝ) ≤ (e : ℝ) * C ∧
      ∀ S : Finset (Fin e → X), (S : Set _) ⊆ supportedEmpiricalPackingTypical P e τ →
        (G e).IsIndepSet (S : Set _) → S.card ≤ A e) →
    ∀ (d : ℕ → ℕ), Tendsto (fun n : ℕ => (d n : ℝ) / Real.log n) atTop (𝓝 0) →
    ∀ (M : ℕ → Type w) [∀ n, Fintype (M n)] (enc : ∀ n, (Fin n → X) → M n)
      (dec : ∀ n, FiniteSideInformationDecoder n (d n) (M n) X Y) (r : ℝ),
    r + C < entropy (fun x => P.real {x}) →
    (∀ᶠ n : ℕ in atTop, Real.log (Fintype.card (M n)) ≤ (n : ℝ) * r) →
    Tendsto (fun n => finiteSideInformationBlockSuccess P hK (enc n) (dec n)) atTop (𝓝 0)

end SublogLookahead.Systems.Logging
