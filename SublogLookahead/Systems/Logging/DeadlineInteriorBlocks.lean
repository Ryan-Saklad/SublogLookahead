module

public import SublogLookahead.Systems.Logging.DeadlineRisk
public import SublogLookahead.Systems.Logging.ChunkColorRecovery
public import SublogLookahead.Systems.Logging.PairwiseLookaheadGroupedLaw
public import SublogLookahead.Foundations.Probability.ProductMeasureCore
public import SublogLookahead.Foundations.Decision.Expectation

@[expose] public section

/-! Simulating every within-block deadline under the original block channel. -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Foundations.Probability
open Foundations.Execution (Prefix restrict)
open Foundations.Decision (mean mean_eq_integral)
open Foundations.Sequence (tapeLaw)
open InformationTheory.SourceCoding (mass_atoms_eq)

variable {X Y M : Type*} {n k d : ℕ}

/-- Fix the side history before block b. For an interior decision the available
local prefix and this history supply the complete original decoder input. For
a decision with a later deadline the current side letter fills unread positions. -/
def deadlineInteriorDecoder (dec : FiniteSideInformationDecoder n d M X Y)
    (b : Fin (n/k)) (h : Prefix (fun _ => Fin k → Y) b) :
    FiniteSideInformationDecoder k d M X Y := fun m i side =>
  dec m (replayChunkIndex n k (.inl (b,i))) fun j _ =>
    match (replayChunkIndex n k).symm j with
    | .inl (c,r) =>
      if hc : c < b then h c hc r
      else if hr : r.val ≤ i.val + d then side r hr
      else side i (Nat.le_add_right _ _)
    | .inr _ => side i (Nat.le_add_right _ _)

/-- Whole-word correctness implies correctness of all the decisions tested
by the interior decoders, including their native side-information deadlines. -/
theorem deadlineInteriorDecoder_correct (dec : FiniteSideInformationDecoder n d M X Y)
    (m : M) (x : Fin n → X) (y : Fin n → Y)
    (ok : ∀ j, dec m j (fun r _ => y r) = x j) (b : Fin (n/k)) :
    deadlineInteriorCorrect (deadlineInteriorDecoder dec b (restrict (replayChunk y) b))
      m (replayChunk x b) (replayChunk y b) := by
  intro i hi
  unfold deadlineInteriorDecoder replayChunk
  rw [← ok]
  congr 1
  funext j hj
  obtain ⟨a, rfl⟩ := (replayChunkIndex n k).surjective j
  rw [replayChunkIndex_inl_val] at hj
  cases a with
  | inl z =>
      obtain ⟨c, r⟩ := z
      rw [replayChunkIndex_inl_val] at hj
      simp only [Equiv.symm_apply_apply]
      by_cases earlier : c < b
      · simp [earlier, restrict]
      have same : c = b := by
        by_contra different
        have next : b.val + 1 ≤ c.val := by omega
        have bound := Nat.mul_le_mul_left k next
        rw [Nat.mul_succ] at bound
        omega
      subst c
      have enough : r.val ≤ i.val + d := by omega
      simp [enough]
  | inr r =>
      have late : (replayChunkIndex n k (.inr r)).val = k * (n/k) + r.val := by
        change n/k * k + r.val = k * (n/k) + r.val
        rw [Nat.mul_comm (n/k) k]
      have bound := Nat.mul_le_mul_left k (show b.val + 1 ≤ n/k from b.isLt)
      rw [Nat.mul_succ] at bound
      omega

variable [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Averaging a statistic of complete chunks uses the product of the block
laws, regardless of the remaining suffix. -/
theorem sum_replayChunks_eq_tensor (P : Measure X) [IsProbabilityMeasure P]
    (n k : ℕ) (g : (Fin (n/k) → Fin k → X) → ℝ) :
    ∑ s, (tapeLaw P n).real {s} * g (replayChunk s) =
      ∑ x, tensor (fun _ => fun v => (tapeLaw P k).real {v}) x * g x := by
  have atoms (x : Fin (n/k) → Fin k → X) :
      (tapeLaw (tapeLaw P k) (n/k)).real {x} =
        tensor (fun _ => fun v => (tapeLaw P k).real {v}) x :=
    measureReal_tapeLaw_singleton _ _
  simp_rw [← atoms]
  change mean (tapeLaw P n) (fun s => g (replayChunk s)) =
    mean (tapeLaw (tapeLaw P k) (n/k)) g
  rw [mean_eq_integral, mean_eq_integral, ← map_replayChunks, integral_map
    (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable]

variable [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  {K : X → Y → ℝ}

/-- The actual encoding message can depend on the final incomplete chunk.
Only the side observations after the last complete block are discarded. -/
theorem finiteSideInformationBlockSuccess_le_interior
    (P : Measure X) [IsProbabilityMeasure P] (hK : IsRowStochastic K)
    (enc : (Fin n → X) → M) (dec : FiniteSideInformationDecoder n d M X Y) (k : ℕ) :
    finiteSideInformationBlockSuccess P hK enc dec ≤
      ∑ s : Fin n → X, (tapeLaw P n).real {s} *
        eventMass (tensor (fun b : Fin (n/k) => tensor (fun j => K (replayChunk s b j))))
          {y | ∀ b, deadlineInteriorCorrect
            (deadlineInteriorDecoder dec b (restrict y b)) (enc s) (replayChunk s b) (y b)} := by
  let μ := pairwiseLookaheadGroupedLaw P hK.toKernel n k
  let E (s : Fin n → X) : Set (Fin (n/k) → Fin k → Y) :=
    {y | ∀ b, deadlineInteriorCorrect (deadlineInteriorDecoder dec b (restrict y b))
       (enc s) (replayChunk s b) (y b)}
  let A (s : Fin n → X) := ({s} : Set _) ×ˢ E s
  have hμ : IsFiniteMeasure μ := by
    unfold μ pairwiseLookaheadGroupedLaw
    infer_instance
  calc
    _ ≤ μ.real (⋃ s, A s) := by
      unfold μ pairwiseLookaheadGroupedLaw finiteSideInformationBlockSuccess
      rw [map_measureReal_apply (measurable_pairwiseLookaheadGroupedMap _ _)
        (Set.toFinite _).measurableSet]
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro w ok
      exact Set.mem_iUnion.mpr ⟨(fun i => (w i).1), rfl, fun b =>
        deadlineInteriorDecoder_correct dec _ _ (fun i => (w i).2) ok b⟩
    _ ≤ ∑ s, μ.real (A s) := measureReal_iUnion_fintype_le A
    _ = _ := by
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold A μ
      rw [pairwiseLookaheadGroupedLaw_fiber_real, ← mass_atoms_eq _ (E s)]
      simp only [pairwiseLookaheadSideRow, measureReal_pi_singleton, hK.toKernel_real_singleton]
      rfl

end SublogLookahead.Systems.Logging
