module

public import SublogLookahead.Foundations.Divergence.Entropy
public import SublogLookahead.Foundations.Execution.Program
public import SublogLookahead.Foundations.Sequence.NoiseTape
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-! # Blockwise prefix prediction below source entropy -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Filter
open SublogLookahead.Foundations.Execution (Prefix restrict)
open SublogLookahead.Foundations.Divergence (entropyBits)
open SublogLookahead.Foundations.Sequence (tapeLaw)
open scoped Classical Topology

/-- The number of early block words predicted incorrectly from the message
and the full past blocks. -/
noncomputable def blockPrefixMistakes {A B M : Type*} {m : ℕ}
    (predict : M → (i : Fin m) → Prefix (fun _ : Fin m => A × B) i → A)
    (msg : M) (blocks : Fin m → A × B) : ℕ :=
  (Finset.univ.filter fun i => predict msg i (restrict blocks i) ≠ (blocks i).1).card

universe u v

/-- Below source entropy, few early-block prediction mistakes have probability
uniformly tending to zero when the sum of the mask, suffix, tail and mistake
description lengths fits a fixed positive fraction of the entropy gap. -/
def BlockwisePrefixPredictionEntropyBound : Prop :=
  ∀ {X : Type u} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Measure X) [IsProbabilityMeasure P] {r : ℝ},
    r < entropyBits (fun x => P.real {x}) →
    ∃ δ : ℝ, 0 < δ ∧ ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ {n m early late tail : ℕ} {M : Type v} [Fintype M]
        (split : (Fin n → X) ≃ ((Fin m → (Fin early → X) × (Fin late → X)) × (Fin tail → X)))
        (enc : (Fin n → X) → M)
        (predict : M → (i : Fin m) →
          Prefix (fun _ : Fin m => (Fin early → X) × (Fin late → X)) i → (Fin early → X))
        (k : ℕ),
        (Fintype.card M : ℝ) ≤ (2 : ℝ)^((n : ℝ) * r) →
        (m : ℝ) + ((m * late + tail + early * k : ℕ) : ℝ) *
          Real.logb 2 (Fintype.card X) ≤ δ * n →
        (tapeLaw P n).real {s | blockPrefixMistakes predict (enc s) (split s).1 < k} ≤ err n

end SublogLookahead.Systems.Logging
