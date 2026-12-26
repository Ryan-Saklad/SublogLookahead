module

public import SublogLookahead.Systems.Logging.DeadlineInteriorBlocks
public import SublogLookahead.Systems.Logging.DeadlineMomentRate

@[expose] public section

/-! A finite success exponent from a deadline-graph score. -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Foundations.Probability
open Foundations.Execution (Prefix)
open Foundations.Sequence (tapeLaw)
open scoped Classical

variable {X Y M : Type*} [Fintype X] [Fintype Y] [Fintype M]
  [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  {K : X → Y → ℝ} {k n d : ℕ}

/-- A bounded graph score with unit exponential budget on every independent
set gives a finite bound on whole-word success. The message on the left is
arbitrary and the score and logarithms on the right are in nats. -/
theorem finiteSideInformationBlockSuccess_le_score (P : Measure X) [IsProbabilityMeasure P]
    (hK : IsRowStochastic K) {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (floor : ∀ x x', (∃ y, 0 < K x y ∧ 0 < K x' y) → β ≤ massOverlap (K x) (K x'))
    (enc : (Fin n → X) → M) (dec : FiniteSideInformationDecoder n d M X Y)
    {C α : ℝ} (hα : 0 ≤ α) (small : α*C ≤ β^(d+1)/2)
    (f : (Fin k → X) → ℝ) (range : ∀ v, f v ∈ Set.Icc 0 C)
    (pack : ∀ A : Finset (Fin k → X), (deadlineGraph k d K).IsIndepSet (A : Set _) →
      ∑ v ∈ A, (tapeLaw P k).real {v} * Real.exp (f v) ≤ 1) :
    finiteSideInformationBlockSuccess P hK enc dec ≤
      Real.exp (α / (1+α) * (Real.log (Fintype.card M) + (n/k : ℕ)*Real.log 2 -
        (n/k : ℕ) * ((∑ v, (tapeLaw P k).real {v} * f v) - α*C^2/2))) := by
  let p (v : Fin k → X) := (tapeLaw P k).real {v}
  let L (v : Fin k → X) := tensor (fun j => K (v j))
  have hp : IsProbVec p := isProbVec_measureReal _
  have hL : IsRowStochastic L := fun v => isProbVec_tensor fun j => hK.row (v j)
  let H (b : Fin (n/k)) := Prefix (fun _ => Fin k → Y) b
  let test (m : M) (b : Fin (n/k)) (h : H b) :=
    deadlineInteriorCorrect (deadlineInteriorDecoder dec b h) m
  let q (m : M) (b : Fin (n/k)) (h : H b) :=
    DeadlineMoment.activeScore L (β^(d+1)/2) f (test m b h)
  have : Nonempty X := nonempty_of_isProbabilityMeasure P
  have : Nonempty M := ⟨enc (fun _ => Classical.choice (inferInstance : Nonempty X))⟩
  have hm : 0 < (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha : 0 ≤ ∑ v, p v * Real.exp (-α * f v) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (hp.nonneg v) (Real.exp_pos _).le
  refine (finiteSideInformationBlockSuccess_le_interior P hK enc dec k).trans
    (DeadlineMoment.balance hα ha hm (DeadlineMoment.negativeMoment_le hp hα f range) ?_)
  intro t
  refine DeadlineMoment.aggregate_le hp hL (fun s => (tapeLaw P n).real {s})
    (fun _ => measureReal_nonneg) (fun s => replayChunk s) (sum_replayChunks_eq_tensor P n k)
    enc hα f q test ?_ ?_ t
  · intro m b h v
    exact DeadlineMoment.activeScore_negative hL f (test m b h) v
      ((mul_le_mul_of_nonneg_left (range v).2 hα).trans small)
  · intro m b h
    apply DeadlineMoment.activeScore_positive hp L (β^(d+1)/2) f (test m b h)
    intro A good
    apply pack A
    intro v hv w hw _ edge
    have low : β^(d+1) ≤ eventMass (L v) {y | ¬test m b h v y} +
        eventMass (L w) {y | ¬test m b h w y} :=
      deadlineInteriorError_add_ge hK hβ hβ₁ floor edge (deadlineInteriorDecoder dec b h) m
    linarith only [low, good v hv, good w hw]

end SublogLookahead.Systems.Logging
