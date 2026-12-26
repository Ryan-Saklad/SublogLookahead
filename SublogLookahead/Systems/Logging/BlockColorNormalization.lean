module

public import SublogLookahead.Systems.Logging.ChunkColorCapacityComparison
public import SublogLookahead.InformationTheory.GraphEntropy.ChromaticEntropy
public import Mathlib.Analysis.Subadditive

@[expose] public section

/-! Normalized chromatic entropy of finite channel block confusability graphs. -/

namespace SublogLookahead.Systems.Logging

open Filter MeasureTheory Finset
open Foundations.Divergence Foundations.Probability
open Foundations.Decision (mean mean_eq_integral)
open Foundations.Sequence (tapeLaw)
open InformationTheory.GraphEntropy (partitionEntropy partitionEntropy_eq_bits_map colorEntropy
  chromaticEntropy
  entropy_minimum colorEntropy_eq_partitionEntropy chromaticEntropy_le_partition)
open InformationTheory.SourceCoding (bits bits_def bits_prod)
open scoped Topology

noncomputable section

variable {X Y : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (P : Measure X) [IsProbabilityMeasure P] (K : X → Y → ℝ)

/-- The least proper coloring entropy of a length-`k` channel block, in bits. -/
noncomputable def blockChromaticEntropy (k : ℕ) : ℝ :=
  letI : Nonempty X := nonempty_of_isProbabilityMeasure P
  chromaticEntropy (finiteChannelBlockConfusability P K k) (tapeLaw P k)

/-- The infimum coloring entropy per source letter over positive block lengths, in bits. -/
noncomputable def normalizedBlockChromaticEntropy : ℝ :=
  sInf ((fun k : ℕ => blockChromaticEntropy P K k / (k : ℝ)) '' Set.Ici 1)

private def splitWord {m n : ℕ} (w : Fin (m+n) → X) : (Fin m → X) × (Fin n → X) :=
  (fun i => w (i.castAdd n), fun j => w (j.natAdd m))

omit [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] in
private theorem splitWord_injective (m n : ℕ) :
    Function.Injective (splitWord : (Fin (m+n) → X) → _) := by
  intro u v h
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact congrFun (congrArg Prod.fst h) j
  · exact congrFun (congrArg Prod.snd h) j

private theorem map_splitWord (m n : ℕ) :
    (tapeLaw P (m+n)).map splitWord = (tapeLaw P m).prod (tapeLaw P n) := by
  apply Measure.ext_of_singleton
  rintro ⟨u,v⟩
  have pre : splitWord ⁻¹' ({(u,v)} : Set ((Fin m → X) × (Fin n → X))) = {Fin.append u v} := by
    have h : splitWord (Fin.append u v) = (u,v) := by
      apply Prod.ext <;> funext i <;> simp [splitWord]
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ← h]
    exact (splitWord_injective m n).eq_iff
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _), pre,
    ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.pi_singleton,
    Measure.pi_singleton, Measure.pi_singleton, Fin.prod_univ_add]
  simp

private def appendColors {m n : ℕ} {A B : Type*}
    (c : (finiteChannelBlockConfusability P K m).Coloring A)
    (d : (finiteChannelBlockConfusability P K n).Coloring B) :
    (finiteChannelBlockConfusability P K (m+n)).Coloring (A × B) :=
  SimpleGraph.Coloring.mk (fun w => (c (splitWord w).1, d (splitWord w).2)) <| by
    intro u v edge eq
    have edge' : u ≠ v ∧ (∀ i, 0 < P.real {u i}) ∧ (∀ i, 0 < P.real {v i}) ∧
        (∀ i, ∃ y, 0 < K (u i) y ∧ 0 < K (v i) y) := edge
    apply edge'.1 (splitWord_injective m n (Prod.ext ?_ ?_))
    · by_contra h
      apply c.valid _ (congrArg Prod.fst eq)
      exact ⟨h, fun i => edge'.2.1 _, fun i => edge'.2.2.1 _, fun i => edge'.2.2.2 _⟩
    · by_contra h
      apply d.valid _ (congrArg Prod.snd eq)
      exact ⟨h, fun i => edge'.2.1 _, fun i => edge'.2.2.1 _, fun i => edge'.2.2.2 _⟩

theorem blockChromaticEntropy_attained (k : ℕ) :
    ∃ c : (finiteChannelBlockConfusability P K k).Coloring (Fin k → X),
      bits ((tapeLaw P k).map (fun w => c w)) = blockChromaticEntropy P K k := by
  let : Nonempty X := nonempty_of_isProbabilityMeasure P
  obtain ⟨c,hc⟩ := (entropy_minimum (finiteChannelBlockConfusability P K k) (tapeLaw P k)).1
  exact ⟨c, (partitionEntropy_eq_bits_map _ _ c).symm.trans
    ((colorEntropy_eq_partitionEntropy _ _ c).symm.trans hc)⟩

/-- The canonical minimum is at most the output entropy of any proper coloring. -/
theorem blockChromaticEntropy_le_map_bits {C : Type*} [Fintype C] [MeasurableSpace C]
    [MeasurableSingletonClass C] {k : ℕ} (c : (finiteChannelBlockConfusability P K k).Coloring C) :
    blockChromaticEntropy P K k ≤ bits ((tapeLaw P k).map (fun w => c w)) := by
  let : Nonempty X := nonempty_of_isProbabilityMeasure P
  exact (chromaticEntropy_le_partition _ _ c).trans_eq (partitionEntropy_eq_bits_map _ _ c)

/-- Concatenating two proper block colors gives a proper color of the joined block.
The two color outputs have independent laws. -/
theorem blockChromaticEntropy_subadditive : Subadditive (blockChromaticEntropy P K) := by
  let : Nonempty X := nonempty_of_isProbabilityMeasure P
  intro m n
  obtain ⟨c,hc⟩ := blockChromaticEntropy_attained P K m
  obtain ⟨d,hd⟩ := blockChromaticEntropy_attained P K n
  let f : (Fin m → X) → (Fin m → X) := c
  let g : (Fin n → X) → (Fin n → X) := d
  let μ := (tapeLaw P m).map f
  let ν := (tapeLaw P n).map g
  have hf : Measurable f := measurable_of_finite f
  have hg : Measurable g := measurable_of_finite g
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  let joined := appendColors P K c d
  have laws : (tapeLaw P (m+n)).map (fun w => joined w) = μ.prod ν := by
    change (tapeLaw P (m+n)).map (Prod.map f g ∘ splitWord) = μ.prod ν
    rw [← Measure.map_map (hf.prodMap hg) (measurable_of_finite _), map_splitWord,
      Measure.map_prod_map _ _ hf hg]
  calc
    blockChromaticEntropy P K (m+n) ≤ partitionEntropy _ (tapeLaw P (m+n)) joined :=
      chromaticEntropy_le_partition _ _ _
    _ = bits (μ.prod ν) := by rw [partitionEntropy_eq_bits_map, laws]
    _ = blockChromaticEntropy P K m + blockChromaticEntropy P K n := by
      rw [bits_prod, ← hc, ← hd]

private theorem blockChromaticEntropy_nonneg (k : ℕ) : 0 ≤ blockChromaticEntropy P K k := by
  obtain ⟨c,hc⟩ := blockChromaticEntropy_attained P K k
  have hp : IsProbabilityMeasure ((tapeLaw P k).map (fun w => c w)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).2 inferInstance
  rw [← hc]
  exact entropyBits_nonneg (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)

private theorem normalizedBlockChromaticEntropy_bddBelow :
    BddBelow (Set.range (fun k : ℕ => blockChromaticEntropy P K k / (k : ℝ))) :=
  ⟨0, fun _ ⟨k,hk⟩ => hk ▸ div_nonneg (blockChromaticEntropy_nonneg P K k) (Nat.cast_nonneg _)⟩

/-- The normalized chromatic entropies converge to their infimum over positive lengths. -/
theorem tendsto_normalizedBlockChromaticEntropy :
    Tendsto (fun k : ℕ => blockChromaticEntropy P K k / (k : ℝ)) atTop
      (𝓝 (normalizedBlockChromaticEntropy P K)) := by
  simpa only [normalizedBlockChromaticEntropy, Subadditive.lim] using
    (blockChromaticEntropy_subadditive P K).tendsto_lim
      (normalizedBlockChromaticEntropy_bddBelow P K)

theorem normalizedBlockChromaticEntropy_le_at {k : ℕ} (hk : 0 < k) :
    normalizedBlockChromaticEntropy P K ≤ blockChromaticEntropy P K k / (k : ℝ) := by
  simpa only [normalizedBlockChromaticEntropy, Subadditive.lim] using
    (blockChromaticEntropy_subadditive P K).lim_le_div
      (normalizedBlockChromaticEntropy_bddBelow P K) hk.ne'

/-- Every strict rate above the normalized limit exceeds the entropy rate of an attained
proper finite-block coloring. -/
theorem exists_block_color_of_normalized_lt {R : ℝ} (hR : normalizedBlockChromaticEntropy P K < R) :
    ∃ k : ℕ, 0 < k ∧ ∃ c : (finiteChannelBlockConfusability P K k).Coloring (Fin k → X),
      bits ((tapeLaw P k).map (fun w => c w)) / (k : ℝ) < R := by
  obtain ⟨k, hk, hkr⟩ := ((tendsto_normalizedBlockChromaticEntropy P K).eventually
    (gt_mem_nhds hR) |>.and (eventually_gt_atTop (0 : ℕ))).exists
  obtain ⟨c,hc⟩ := blockChromaticEntropy_attained P K k
  exact ⟨k,hkr,c,hc ▸ hk⟩

/-- The capacity-form strong converse gives the lower side of the Marton comparison
after normalizing the chromatic block sequence. -/
theorem capacity_form_le_normalizedBlockChromaticEntropy [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (hK : IsRowStochastic K) :
    finiteChannelComplementaryGraphEntropy P K / Real.log 2 ≤
      normalizedBlockChromaticEntropy P K := by
  apply ge_of_tendsto (tendsto_normalizedBlockChromaticEntropy P K)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  obtain ⟨c,hc⟩ := blockChromaticEntropy_attained P K k
  rw [← hc]
  have h := complementary_graph_entropy_le_block_color P hK hk c
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [bits, entropyBits_eq_entropy_div_log_two]
  rw [div_right_comm]
  exact (div_le_div_iff_of_pos_right hlog).2 h

end
end SublogLookahead.Systems.Logging
