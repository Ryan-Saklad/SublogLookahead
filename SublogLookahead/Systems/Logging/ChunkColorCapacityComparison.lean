module

public import SublogLookahead.Systems.Logging.ComplementaryGraphReplay
public import SublogLookahead.Systems.Logging.ChunkColorAchievability

@[expose] public section

namespace SublogLookahead.Systems.Logging

open Filter MeasureTheory
open Foundations.Divergence Foundations.Probability Foundations.Sequence
open scoped Topology

/-- The capacity-form replay threshold is a lower bound on the per-source-letter
entropy of every fixed proper block coloring. -/
theorem complementary_graph_entropy_le_block_color {X Y C : Type*} [Fintype X] [Fintype Y]
    [Fintype C] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace C] [MeasurableSingletonClass C] (P : Measure X) [IsProbabilityMeasure P]
    {K : X → Y → ℝ} (hK : IsRowStochastic K) {k : ℕ} (hk : 0 < k)
    (color : (finiteChannelBlockConfusability P K k).Coloring C) :
    finiteChannelComplementaryGraphEntropy P K ≤
      entropy (fun c => ((tapeLaw P k).map (fun w => color w)).real {c}) / (k : ℝ) := by
  let h := entropy (fun c => ((tapeLaw P k).map (fun w => color w)).real {c}) / (k : ℝ)
  let threshold := finiteChannelComplementaryGraphEntropy P K
  change threshold ≤ h
  by_contra! gap
  let r := (h + threshold) / 2
  let R := r / Real.log 2
  have lr : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrate : entropyBits (fun c => ((tapeLaw P k).map (fun w => color w)).real {c}) /
      (k : ℝ) < R := by
    rw [entropyBits_eq_entropy_div_log_two, div_right_comm]
    apply (div_lt_div_iff_of_pos_right lr).mpr
    change h < r
    dsimp only [r]
    linarith only [gap]
  obtain ⟨s, enc, dec, size, success⟩ := finiteChunkColorAchievability P hK hk color hrate
  have hcard : ∀ᶠ n : ℕ in atTop,
      Real.log (Fintype.card (ChunkColorMessage X n k s)) ≤ (n : ℝ) * r := by
    filter_upwards [size] with n hn
    have hX : Nonempty X := nonempty_of_isProbabilityMeasure P
    have hM : Nonempty (ChunkColorMessage X n k s) := ⟨enc n (fun _ => Classical.choice hX)⟩
    have positive : 0 < (Fintype.card (ChunkColorMessage X n k s) : ℝ) :=
      by exact_mod_cast Fintype.card_pos
    calc
      _ ≤ Real.log ((2 : ℝ) ^ ((n : ℝ) * R)) := Real.log_le_log positive hn
      _ = (n : ℝ) * r := by
        rw [Real.log_rpow (by norm_num), mul_assoc]
        unfold R
        rw [div_mul_cancel₀ _ lr.ne']
  have hd : Tendsto (fun n : ℕ => ((k - 1 : ℕ) : ℝ) / Real.log n) atTop (𝓝 0) := by
    have logs : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp logs).const_mul (((k - 1 : ℕ) : ℝ))
  have fail := finite_side_information_complementary_strong_converse P hK
    (fun _ => k - 1) hd (fun n => ChunkColorMessage X n k s) enc dec r
    (by change r < threshold; dsimp only [r]; linarith only [gap]) hcard
  exact zero_ne_one (tendsto_nhds_unique fail success)

end SublogLookahead.Systems.Logging
