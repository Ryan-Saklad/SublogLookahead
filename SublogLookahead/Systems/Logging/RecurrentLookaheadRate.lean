module

public import SublogLookahead.Systems.Logging.RecurrentLookaheadRateStatement
public import SublogLookahead.Systems.Logging.DeadlineExponential
public import SublogLookahead.Systems.Logging.MartonReverse

@[expose] public section

/-! The smallest recurring deadline determines the reliable rate, even if
the entire side word is available at all other lengths. -/

namespace SublogLookahead.Systems.Logging

open Filter MeasureTheory Foundations.Probability
open scoped Topology

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
  [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  (P : Measure X) [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K)

/-- At each delay a reliable fixed rate exists. -/
theorem fixedDeadline_achievable_rates_nonempty (d : ℕ) :
    {r | FiniteSideInformationFixedLookaheadRateAchievable P hK d r}.Nonempty := by
  let U := fixedDeadlineSupportedGraphRate P K (d+1) d +
    (d:ℝ) * Real.logb 2 (Fintype.card (FiniteSourceSupport P)) / (d+1:ℕ)
  have achievable : FiniteSideInformationFixedLookaheadRateAchievable P hK d (U+1) := by
    apply finiteSideInformationFixedLookaheadRateAchievable_of_support P hK d
    apply fixedDeadline_graphEntropy_rate_achievable (finiteSourceSupportedLaw P)
      (finiteSourceSupportedLaw_fullSupport P) (K := fun x y => K x.val y) (fun x => hK x.val)
      (Nat.succ_pos d) (Nat.le_succ d)
    rw [add_div]
    exact lt_add_one U
  exact ⟨U+1, achievable⟩

/-- The supported complementary graph entropy lower-bounds every fixed
lookahead infimum, in bits. -/
theorem normalizedBlockChromaticEntropy_le_fixedLookaheadRate (d : ℕ) :
    normalizedBlockChromaticEntropy P K ≤ finiteSideInformationFixedLookaheadRate P hK d := by
  rw [normalizedBlockChromaticEntropy_eq_capacity_form P hK]
  refine le_csInf (fixedDeadline_achievable_rates_nonempty P hK d) ?_
  intro r hr
  obtain ⟨size, enc, dec, budget, reliable⟩ := hr
  by_contra! below
  have wait : Tendsto (fun n : ℕ => (d:ℝ) / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have fails := finite_side_information_complementary_strong_converse P hK (fun _ => d) wait
    (fun n => Fin (size n)) enc dec (r * Real.log 2)
    ((lt_div_iff₀ (Real.log_pos one_lt_two)).1 below) (log_message_budget_of_code P size enc budget)
  exact one_ne_zero (tendsto_nhds_unique reliable fails)

/-- A subsequence with the fixed delay forces an operational lower
bound, regardless of the remaining delays. -/
theorem fixedLookaheadRate_le_of_frequently_eq {d : ℕ → ℕ} {d₀ : ℕ}
    (often : ∃ᶠ n in atTop, d n = d₀) {r : ℝ}
    (achievable : FiniteSideInformationScheduledRateAchievable P hK d r) :
    finiteSideInformationFixedLookaheadRate P hK d₀ ≤ r := by
  obtain ⟨size,enc,dec,budget,reliable⟩ := achievable
  by_contra! below
  let gap := Real.log 2 * (finiteSideInformationFixedLookaheadRate P hK d₀ - r)
  have pos : 0 < gap := mul_pos (Real.log_pos one_lt_two) (sub_pos.mpr below)
  obtain ⟨β, hp, hle, floor⟩ := exists_positive_row_overlap_floor hK
  obtain ⟨c,hc,bound⟩ := finite_side_information_deadline_exponential_converse.{u,v,0}
    (Nat.card {x : X // 0 < P.real {x}}) pos
  let q := Real.exp (-c * β^(d₀+1) / (d₀+1 : ℝ))
  have qlt : q < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) (by positivity))
      (by positivity))
  have tends : Tendsto (fun n : ℕ => 2 * q^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le qlt).const_mul (2:ℝ)
  obtain ⟨n,heq,hsucc,hsmall,hbudget⟩ :=
    (often.and_eventually ((reliable.eventually (eventually_gt_nhds (show (1:ℝ)/2 < 1 by norm_num))).and
      ((tends.eventually (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num))).and
        (log_message_budget_of_code P size enc budget)))).exists
  have fails : finiteSideInformationBlockSuccess P hK (enc n) (dec n) ≤ 2 * q^n := by
    calc
      _ ≤ 2 * Real.exp (-c * n * β^(d n+1) / (d n+1 : ℝ)) := by
        apply bound P le_rfl hK hp hle (fun x y _ _ => floor x y) (enc n) (dec n)
        rw [heq]
        convert hbudget using 1
        dsimp [gap]
        ring
      _ = 2 * q^n := by
        rw [heq]
        dsimp [q]
        rw [← Real.exp_nat_mul]
        congr 2
        ring
  exact (not_lt.mpr fails) (hsmall.trans hsucc)

/-- Any schedule with a finite lower limit has exactly the rate at that fixed delay. -/
theorem finite_side_information_recurrent_lookahead_rate :
    FiniteSideInformationRecurrentLookaheadRate := by
  intro X Y _ _ _ _ _ _ P _ K hK d d₀ later often
  let Rates : Set ℝ := {r | FiniteSideInformationScheduledRateAchievable P hK d r}
  let Fixed : Set ℝ := {r | FiniteSideInformationFixedLookaheadRateAchievable P hK d₀ r}
  have extend : Fixed ⊆ Rates :=
    fun _ hr => scheduled_rate_achievable_of_eventually_le P hK (a := fun _ => d₀) later hr
  have lower : ∀ r ∈ Rates, sInf Fixed ≤ r :=
    fun _ hr => fixedLookaheadRate_le_of_frequently_eq P hK often hr
  have nonempty : Fixed.Nonempty := fixedDeadline_achievable_rates_nonempty P hK d₀
  change sInf Rates = sInf Fixed
  exact le_antisymm (le_csInf nonempty fun _ hr =>
    csInf_le (show BddBelow Rates from ⟨sInf Fixed,lower⟩) (extend hr))
    (le_csInf (nonempty.mono extend) lower)

end SublogLookahead.Systems.Logging
