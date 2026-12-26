module

public import SublogLookahead.Systems.Logging.DivergingLookaheadRateStatement
public import SublogLookahead.Systems.Logging.BlockColorNormalization

@[expose] public section

namespace SublogLookahead.Systems.Logging

open Filter MeasureTheory Foundations.Probability
open scoped Topology

variable {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

omit [MeasurableSingletonClass Y] in
/-- A larger deadline gives the original decoder all the side information it used.
Only the eventual relation between schedules matters for reliability. -/
theorem scheduled_rate_achievable_of_eventually_le (P : Measure X) {K : X → Y → ℝ}
    (hK : IsRowStochastic K) {a d : ℕ → ℕ} (later : ∀ᶠ n in atTop, a n ≤ d n) {R : ℝ}
    (achievable : FiniteSideInformationScheduledRateAchievable P hK a R) :
    FiniteSideInformationScheduledRateAchievable P hK d R := by
  classical
  obtain ⟨size,enc,dec,budget,reliable⟩ := achievable
  let decode (n : ℕ) : FiniteSideInformationDecoder n (d n) (Fin (size n)) X Y :=
    fun m i read => if h : a n ≤ d n then
      dec n m i (fun j hj => read j (hj.trans (Nat.add_le_add_left h _)))
      else dec n m i (fun _ _ => read i (Nat.le_add_right _ _))
  refine ⟨size,enc,decode,budget,reliable.congr' ?_⟩
  filter_upwards [later] with n hn
  simp only [finiteSideInformationBlockSuccess, decode, dite_eq_left hn]

/-- Every strict rate above the normalized block chromatic entropy is achievable
on each schedule tending to infinity. -/
theorem scheduled_rate_achievable_of_block_chromatic_entropy (P : Measure X)
    [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K)
    {d : ℕ → ℕ} (diverges : Tendsto d atTop atTop) {R : ℝ}
    (hR : normalizedBlockChromaticEntropy P K < R) :
    FiniteSideInformationScheduledRateAchievable P hK d R := by
  classical
  obtain ⟨k,hk,c,hc⟩ := exists_block_color_of_normalized_lt P K hR
  obtain ⟨r,enc,dec,budget,reliable⟩ := finiteChunkColorAchievability P hK hk c hc
  apply scheduled_rate_achievable_of_eventually_le P hK (a := fun _ => k-1)
    (tendsto_atTop.1 diverges (k-1))
  let e (n : ℕ) := Fintype.equivFin (ChunkColorMessage X n k r)
  refine ⟨fun n => Fintype.card (ChunkColorMessage X n k r),
    fun n w => e n (enc n w), fun n m => dec n ((e n).symm m), budget, ?_⟩
  exact reliable.congr fun n => by simp only [finiteSideInformationBlockSuccess, Equiv.symm_apply_apply]

omit [Fintype X] [MeasurableSingletonClass X] in
/-- An eventual base-two cardinality budget bounds the natural log of the message count.
An encoder on a probability space guarantees a positive message count at every length. -/
theorem log_message_budget_of_code (P : Measure X) [IsProbabilityMeasure P] (size : ℕ → ℕ)
    (enc : ∀ n, (Fin n → X) → Fin (size n)) {r : ℝ}
    (budget : ∀ᶠ n : ℕ in atTop, (size n : ℝ) ≤ (2 : ℝ)^((n : ℝ)*r)) :
    ∀ᶠ n : ℕ in atTop, Real.log (Fintype.card (Fin (size n))) ≤ (n : ℝ) * (r * Real.log 2) := by
  have hsource : Nonempty X := nonempty_of_isProbabilityMeasure P
  filter_upwards [budget] with n hn
  have hsize : 0 < (size n : ℝ) := by
    exact_mod_cast Nat.zero_lt_of_lt (enc n (fun _ => Classical.choice hsource)).isLt
  simp only [Fintype.card_fin]
  calc
    _ ≤ Real.log ((2 : ℝ)^((n : ℝ)*r)) := Real.log_le_log hsize hn
    _ = _ := by rw [Real.log_rpow (by norm_num), mul_assoc]

/-- For a diverging sublogarithmic schedule, the operational infimum lies between
the capacity-form strong converse and the normalized optimum coloring rate. -/
theorem scheduled_rate_bounds_of_diverging_sublogarithmic (P : Measure X)
    [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K) :
    FiniteSideInformationDivergingSublogarithmicBounds P hK
      (finiteChannelComplementaryGraphEntropy P K / Real.log 2)
      (normalizedBlockChromaticEntropy P K) := by
  intro d diverges sublog
  let L := finiteChannelComplementaryGraphEntropy P K / Real.log 2
  let U := normalizedBlockChromaticEntropy P K
  let Rates : Set ℝ := {R | FiniteSideInformationScheduledRateAchievable P hK d R}
  have upper (R : ℝ) (hR : U < R) : R ∈ Rates :=
    scheduled_rate_achievable_of_block_chromatic_entropy P hK diverges hR
  have lower (R : ℝ) (hR : R ∈ Rates) : L ≤ R := by
    obtain ⟨size,enc,dec,budget,reliable⟩ := hR
    by_contra! gap
    have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
    have count := log_message_budget_of_code P size enc budget
    have fail := finite_side_information_complementary_strong_converse P hK d sublog
      (fun n => Fin (size n)) enc dec (R * Real.log 2)
      ((lt_div_iff₀ hlog).1 gap) count
    exact zero_ne_one (tendsto_nhds_unique fail reliable)
  change L ≤ sInf Rates ∧ sInf Rates ≤ U
  refine ⟨le_csInf ⟨U+1,upper _ (by linarith)⟩ lower, ?_⟩
  by_contra! gap
  let R := (U + sInf Rates)/2
  have bound := csInf_le (show BddBelow Rates from ⟨L,lower⟩) (upper R (by dsimp [R]; linarith))
  dsimp [R] at bound
  linarith

/-- The reverse Marton inequality suffices to identify every diverging
sublogarithmic schedule's replay rate with the capacity-form cutoff. -/
theorem diverging_sublogarithmic_rate_of_marton_reverse (P : Measure X)
    [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K)
    (reverse : normalizedBlockChromaticEntropy P K ≤
      finiteChannelComplementaryGraphEntropy P K / Real.log 2) :
    FiniteSideInformationDivergingSublogarithmicRate P hK
      (finiteChannelComplementaryGraphEntropy P K / Real.log 2) := by
  intro d hdiv hsub
  obtain ⟨lo,hi⟩ := scheduled_rate_bounds_of_diverging_sublogarithmic P hK d hdiv hsub
  exact le_antisymm (hi.trans reverse) lo

end SublogLookahead.Systems.Logging
