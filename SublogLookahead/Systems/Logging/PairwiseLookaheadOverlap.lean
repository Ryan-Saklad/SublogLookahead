module

public import SublogLookahead.Systems.Logging.PairwiseLookaheadBlocks
public import SublogLookahead.Foundations.Probability.MassOverlap

@[expose] public section

/-! Uniform overlap of supported channel rows and their full blocks. -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Finset
open Foundations.Probability
open Foundations.Sequence (tapeLaw tapeLaw_map_eval)

variable {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace X]
  [MeasurableSingletonClass X]

omit [MeasurableSingletonClass X] in
/-- The positive pairwise overlaps of supported rows have a uniform positive
lower bound, including each row's overlap with itself. -/
theorem exists_supported_row_overlap (P : Measure X) [IsProbabilityMeasure P]
    {K : X → Y → ℝ} (hK : IsRowStochastic K) (h : PairwiseConfusableOnSupport P K) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧
      ∀ a b, 0 < P.real {a} → 0 < P.real {b} → β ≤ massOverlap (K a) (K b) := by
  classical
  let S := {x : X // 0 < P.real {x}}
  let _ : Nonempty S := finite_source_support_nonempty P
  let row (p : S × S) := massOverlap (K p.1.1) (K p.2.1)
  let β := min 1 (univ.inf' univ_nonempty row)
  have hpos (p : S × S) : 0 < row p :=
    (massOverlap_pos_iff (hK.nonneg p.1.1) (hK.nonneg p.2.1)).2 (h _ _ p.1.2 p.2.2)
  refine ⟨β, lt_min zero_lt_one ((lt_inf'_iff _).mpr (fun p _ => hpos p)), min_le_left .., ?_⟩
  intro a b ha hb
  exact (min_le_right ..).trans (inf'_le row (mem_univ ((⟨a, ha⟩, ⟨b, hb⟩) : S × S)))

omit [Fintype X] in
private theorem source_coordinate_mass_pos (P : Measure X) [IsProbabilityMeasure P]
    {n : ℕ} {s : Fin n → X} (hs : 0 < (tapeLaw P n).real {s}) (i : Fin n) :
    0 < P.real {s i} := by
  rw [← tapeLaw_map_eval P i,
    map_measureReal_apply (measurable_pi_apply i) (measurableSet_singleton _)]
  exact hs.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr rfl))

omit [Fintype X] in
/-- Positive source words in any full block have product output overlap at least
the one-letter overlap floor raised to the block length. -/
theorem supported_replay_chunk_overlap (P : Measure X) [IsProbabilityMeasure P]
    {K : X → Y → ℝ} (hK : IsRowStochastic K) {β : ℝ} (hβ : 0 ≤ β)
    (uniform : ∀ a b, 0 < P.real {a} → 0 < P.real {b} → β ≤ massOverlap (K a) (K b))
    {n L : ℕ} (b : Fin (n/L)) (s t : Fin n → X)
    (hs : 0 < (tapeLaw P n).real {s}) (ht : 0 < (tapeLaw P n).real {t}) :
    β ^ L ≤ massOverlap
      (fun y : Fin L → Y => ∏ j, K (replayChunk s b j) (y j))
      (fun y : Fin L → Y => ∏ j, K (replayChunk t b j) (y j)) := by
  classical
  calc
    β ^ L = ∏ _j : Fin L, β := by simp
    _ ≤ ∏ j : Fin L, massOverlap (K (replayChunk s b j)) (K (replayChunk t b j)) :=
      prod_le_prod₀ (fun _ _ => hβ) fun j _ =>
        uniform _ _ (source_coordinate_mass_pos P hs _) (source_coordinate_mass_pos P ht _)
    _ ≤ _ := prod_massOverlap_le (fun j => hK.nonneg (replayChunk s b j))
      (fun j => hK.nonneg (replayChunk t b j))

end SublogLookahead.Systems.Logging
