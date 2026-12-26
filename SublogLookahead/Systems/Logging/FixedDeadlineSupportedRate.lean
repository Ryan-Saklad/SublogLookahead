module

public import SublogLookahead.Systems.Logging.FiniteSourceSupport
public import SublogLookahead.Systems.Logging.FixedDeadlineGraphRate
public import SublogLookahead.Systems.Logging.FixedDeadlineAchievability

@[expose] public section

/-! The exact fixed-lookahead rate in terms of deadline graphs on the source support. -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Filter Foundations.Probability
open Foundations.Sequence (tapeLaw)
open InformationTheory.GraphEntropy
open scoped Topology

universe u v w

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]

private noncomputable def sourceSupportRetract (P : Measure X) [IsProbabilityMeasure P]
    (x : X) : FiniteSourceSupport P := by
  classical
  exact if h : 0 < P.real {x} then ⟨x,h⟩ else Classical.choice (finite_source_support_nonempty P)

omit [MeasurableSingletonClass X] in
private theorem sourceSupportRetract_val (P : Measure X) [IsProbabilityMeasure P]
    (x : FiniteSourceSupport P) : sourceSupportRetract P x.val = x := by
  simp only [sourceSupportRetract, dite_eq_left x.property]

/-- A rate lower bound on the positive-support source is a lower bound for
codes on the original alphabet. -/
theorem finiteSideInformationFixedLookaheadRateLowerBound_of_support
    (P : Measure X) [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K)
    (d : ℕ) (lower : ℝ)
    (low : FiniteSideInformationFixedLookaheadRateLowerBound.{u,v,w} (finiteSourceSupportedLaw P)
      (K := fun x y => K x.val y) (fun x => hK x.val) d lower) :
    FiniteSideInformationFixedLookaheadRateLowerBound.{u,v,w} P hK d lower := by
  intro M _ enc dec R rate reliable
  let f : FiniteSourceSupport P ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
  let g := sourceSupportRetract P
  let en (n : ℕ) (s : Fin n → FiniteSourceSupport P) := enc n (fun i => f (s i))
  let de (n : ℕ) : FiniteSideInformationDecoder n d (M n) (FiniteSourceSupport P) Y :=
    fun msg i y => g (dec n msg i y)
  refine low M en de R rate ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le reliable tendsto_const_nhds
    (fun n => finiteSideInformationBlockSuccess_relabel_le (finiteSourceSupportedLaw P) P f
      (finiteSourceSupportedLaw_map P) g (sourceSupportRetract_val P) hK (fun s => hK s.val)
      (enc n) (dec n))
    (fun n => finiteSideInformationBlockSuccess_le_one (finiteSourceSupportedLaw P)
      (fun s => hK s.val) (en n) (de n))

/-- A reliable positive-support code extends to the original source alphabet
at exactly the same message sizes. -/
theorem finiteSideInformationFixedLookaheadRateAchievable_of_support
    (P : Measure X) [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K)
    (d : ℕ) (R : ℝ)
    (achievable : FiniteSideInformationFixedLookaheadRateAchievable (finiteSourceSupportedLaw P)
      (K := fun x y => K x.val y) (fun x => hK x.val) d R) :
    FiniteSideInformationFixedLookaheadRateAchievable P hK d R := by
  obtain ⟨size, enc, dec, rate, reliable⟩ := achievable
  let f : FiniteSourceSupport P ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
  let g := sourceSupportRetract P
  let en (n : ℕ) (s : Fin n → X) := enc n (fun i => g (s i))
  let de (n : ℕ) : FiniteSideInformationDecoder n d (Fin (size n)) X Y :=
    fun m i y => f (dec n m i y)
  refine ⟨size, en, de, rate, ?_⟩
  refine reliable.congr fun n => ?_
  exact (finiteSideInformationBlockSuccess_relabel_of_leftInverse (finiteSourceSupportedLaw P) P
    f (finiteSourceSupportedLaw_map P) g (sourceSupportRetract_val P) hK (fun s => hK s.val)
      (enc n) (dec n)).symm

/-- The normalized graph entropy of the interior deadlines in a length-k block
of the positive-support source. -/
noncomputable def fixedDeadlineSupportedGraphRate
    (P : Measure X) (K : X → Y → ℝ) (k d : ℕ) : ℝ :=
  graphEntropy (deadlineGraph k d (fun (x : FiniteSourceSupport P) y => K x.val y))
    (tapeLaw (finiteSourceSupportedLaw P) k) / (k : ℝ)

/-- For every block at least as long as the lookahead, the reliable fixed-lookahead
rate lies within the cost of its late source letters of its normalized graph entropy. -/
theorem fixedDeadline_supportedGraph_rate_bounds
    (P : Measure X) [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K)
    {k d : ℕ} (hk : 0 < k) (hdk : d ≤ k) :
    fixedDeadlineSupportedGraphRate P K k d ≤ finiteSideInformationFixedLookaheadRate P hK d ∧
    finiteSideInformationFixedLookaheadRate P hK d ≤ fixedDeadlineSupportedGraphRate P K k d +
      (d : ℝ) * Real.logb 2 (Fintype.card (FiniteSourceSupport P)) / (k : ℝ) := by
  classical
  let L := fixedDeadlineSupportedGraphRate P K k d
  let U := L + (d : ℝ) * Real.logb 2 (Fintype.card (FiniteSourceSupport P)) / (k : ℝ)
  let Rates : Set ℝ := {R | FiniteSideInformationFixedLookaheadRateAchievable P hK d R}
  have upper (R : ℝ) (hR : U < R) : R ∈ Rates := by
    apply finiteSideInformationFixedLookaheadRateAchievable_of_support P hK d R
    apply fixedDeadline_graphEntropy_rate_achievable (finiteSourceSupportedLaw P)
      (finiteSourceSupportedLaw_fullSupport P) (K := fun s y => K s.val y) (fun s => hK s.val) hk hdk
    simpa only [U, L, fixedDeadlineSupportedGraphRate, add_div] using hR
  have lower (R : ℝ) (hR : R ∈ Rates) : L ≤ R := by
    obtain ⟨size, enc, dec, budget, lim⟩ := hR
    have bound : FiniteSideInformationFixedLookaheadRateLowerBound.{u,v,0} P hK d L :=
      finiteSideInformationFixedLookaheadRateLowerBound_of_support.{u,v,0} P hK d L
        (fixedDeadline_graphEntropy_rate_lower.{u,v,0} (finiteSourceSupportedLaw P)
          (finiteSourceSupportedLaw_fullSupport P) (K := fun s y => K s.val y)
          (fun s => hK s.val) hk d)
    exact bound (fun n => Fin (size n)) enc dec R (by simpa only [Fintype.card_fin] using budget) lim
  change L ≤ sInf Rates ∧ sInf Rates ≤ U
  refine ⟨le_csInf ⟨U+1, upper _ (by linarith)⟩ lower, ?_⟩
  by_contra! contrary
  let R := (U + sInf Rates)/2
  have hR : U < R := by dsimp [R]; linarith
  have bound := csInf_le (show BddBelow Rates from ⟨L, lower⟩) (upper R hR)
  dsimp [R] at bound
  linarith

/-- Normalized deadline-block graph entropy converges to the operational rate
at every fixed lookahead on a finite iid source. -/
theorem fixedDeadline_supportedGraphRate_tendsto
    (P : Measure X) [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K) (d : ℕ) :
    FiniteSideInformationFixedLookaheadRateCharacterization P hK d
      (fun k => fixedDeadlineSupportedGraphRate P K k d) := by
  unfold FiniteSideInformationFixedLookaheadRateCharacterization
  let R := finiteSideInformationFixedLookaheadRate P hK d
  let C := (d : ℝ) * Real.logb 2 (Fintype.card (FiniteSourceSupport P))
  have vanishes : Tendsto (fun k : ℕ => C/(k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  have lower : Tendsto (fun k : ℕ => R-C/(k : ℝ)) atTop (𝓝 R) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := R)).sub vanishes
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_ge_atTop d] with k hk hdk
    exact sub_le_iff_le_add.mpr (fixedDeadline_supportedGraph_rate_bounds P hK hk hdk).2
  · filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_ge_atTop d] with k hk hdk
    exact (fixedDeadline_supportedGraph_rate_bounds P hK hk hdk).1

end SublogLookahead.Systems.Logging
