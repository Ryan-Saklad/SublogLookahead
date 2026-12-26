module

public import SublogLookahead.Systems.Logging.SublogarithmicSuccessStatement
public import SublogLookahead.Systems.Logging.RecurrentLookaheadRate

@[expose] public section

namespace SublogLookahead.Systems.Logging

open Filter MeasureTheory Foundations.Probability
open scoped Topology

universe u v w

/-- For fixed positive c and β, sublogarithmic lookahead leaves an exponent
larger than n^(1-ε), even after absorbing the prefactor two. -/
theorem deadline_exponential_le_of_sublogarithmic {β c : ℝ} (hb : 0 < β) (hc : 0 < c)
    (d : ℕ → ℕ) (hd : Tendsto (fun n : ℕ => (d n : ℝ) / Real.log n) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 * Real.exp (-c * n * β^(d n+1) / (d n+1 : ℝ)) ≤
      Real.exp (-((n:ℝ)^(1-ε))) := by
  have logs : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have width : Tendsto (fun n : ℕ => ((d n:ℝ)+1) / Real.log n) atTop (𝓝 0) := by
    simpa [add_div, one_div] using hd.add (tendsto_inv_atTop_zero.comp logs)
  have ends : Tendsto (fun n : ℕ => (Real.log 2 - Real.log c) / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop logs
  have small : Tendsto (fun n : ℕ =>
      ((1-Real.log β)*((d n:ℝ)+1) + (Real.log 2 - Real.log c)) / Real.log n) atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
      (width.const_mul (1-Real.log β)).add ends
  let δ := min ε 1
  have dpos : 0 < δ := lt_min he zero_lt_one
  filter_upwards [small.eventually (eventually_lt_nhds dpos), eventually_gt_atTop (1:ℕ)] with n hn large
  have h1 : (1:ℝ) < n := by exact_mod_cast large
  have hp : 0 < (n:ℝ) := zero_lt_one.trans h1
  have scale : 2 * (n:ℝ)^(1-δ) ≤ c*n*β^(d n+1) / (d n+1:ℝ) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hp,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul hc.ne' hp.ne', Real.log_pow, Nat.cast_add, Nat.cast_one]
    have cost := (div_lt_iff₀ (Real.log_pos h1)).mp hn
    linarith only [cost,Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<d n+1)]
  have enough : (1:ℝ) ≤ (n:ℝ)^(1-δ) :=
    Real.one_le_rpow h1.le (sub_nonneg.mpr (min_le_right _ _))
  have weaker : (n:ℝ)^(1-ε) ≤ (n:ℝ)^(1-δ) :=
    Real.rpow_le_rpow_of_exponent_le h1.le (sub_le_sub_left (min_le_left _ _) _)
  rw [← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_add, Real.exp_le_exp,
    neg_mul, neg_mul, neg_div]
  linarith only [scale, enough, weaker, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

/-- A strict gap below complementary graph entropy forces success at most
exp(-n^(1-ε)) eventually on every sublogarithmic schedule. -/
theorem finite_side_information_sublogarithmic_success :
    FiniteSideInformationSublogarithmicSuccess.{u,v,w} := by
  intro X Y _ _ _ _ _ _ P _ K hK d hd M _ enc dec r below budget ε he
  obtain ⟨β,hp,h1,floor⟩ := exists_positive_row_overlap_floor hK
  obtain ⟨c,hc,bound⟩ := finite_side_information_deadline_exponential_converse.{u,v,w}
    (Nat.card {x : X // 0 < P.real {x}}) (sub_pos.mpr below)
  filter_upwards [budget,deadline_exponential_le_of_sublogarithmic hp hc d hd he] with n hn small
  refine le_trans (bound P le_rfl hK hp h1 (fun x y _ _ => floor x y) (enc n) (dec n) ?_) small
  have lower := normalizedBlockChromaticEntropy_le_fixedLookaheadRate P hK (d n)
  rw [normalizedBlockChromaticEntropy_eq_capacity_form P hK] at lower
  refine hn.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
  linarith only [(div_le_iff₀ (Real.log_pos one_lt_two)).mp lower]

end SublogLookahead.Systems.Logging
