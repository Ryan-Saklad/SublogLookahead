module

public import SublogLookahead.InformationTheory.SourceCoding.SuccessConditionedEntropyStatement
public import SublogLookahead.Foundations.Decision.Expectation
public import SublogLookahead.Foundations.Divergence.KL
public import SublogLookahead.Foundations.Divergence.KLRatioCap
import SublogLookahead.InformationTheory.SourceCoding.ConditionalAEP
public import Mathlib.Probability.ConditionalProbability

public section

/-! # Finite source entropy under success conditioning

The conditional-to-unconditional likelihood ratio is bounded by the inverse
success probability. The shift in expected self-information is bounded by
the iid information variance and the success odds. All logarithms are natural.
-/

namespace SublogLookahead.InformationTheory.SourceCoding

open Finset MeasureTheory
open SublogLookahead.Foundations.Decision (expectation)
open SublogLookahead.Foundations.Divergence (entropy entropy_eq_neg_sum kl)
open SublogLookahead.Foundations.Probability
open SublogLookahead.Foundations.Sequence (tapeLaw)
open scoped ProbabilityTheory

/-- If s times a probability vector q is dominated by p, the squared shift
in the expectation of any observable is bounded by the variance under p
times the failure-to-success odds. -/
theorem mean_shift_sq_le_of_domination {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsProbVec p) (hq : IsProbVec q) {s : ℝ} (hs : 0 < s)
    (dom : ∀ x, s * q x ≤ p x) (f : X → ℝ) :
    s * (expectation q f - expectation p f)^2 ≤ (1 - s) * Foundations.Decision.variance p f := by
  classical
  have hle : s ≤ 1 := by
    have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset X)) => dom x)
    simpa only [← mul_sum, hp.sum_eq_one, hq.sum_eq_one, mul_one] using h
  rcases hle.eq_or_lt with rfl | hlt
  · have he : ∑ x, (p x - q x) = 0 := by rw [sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self]
    have heq : p = q := funext fun x => sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun i _ => sub_nonneg.mpr (by simpa only [one_mul] using dom i))).mp he x (mem_univ _))
    simp [heq]
  let m := expectation p f
  let a := expectation q f
  let c := (m - s*a) / (1-s)
  have hcenter : s * (a - c)^2 ≤ Foundations.Decision.variance p f + (m-c)^2 := by
    calc
      _ ≤ s * (Foundations.Decision.variance q f + (a-c)^2) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Foundations.Decision.variance_nonneg hq.nonneg f)) hs.le
      _ = s * expectation q (fun x => (f x-c)^2) := by
        rw [Foundations.Decision.expectation_sq_sub hq.sum_eq_one]
      _ ≤ expectation p (fun x => (f x-c)^2) := by
        simp only [expectation, mul_sum, ← mul_assoc]
        exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (dom x) (sq_nonneg _)
      _ = _ := Foundations.Decision.expectation_sq_sub hp.sum_eq_one f c
  have h1 : 0 < 1-s := sub_pos.mpr hlt
  have ha : (a-c)*(1-s) = a-m := by dsimp [c]; field_simp; ring
  have hm : (m-c)*(1-s) = s*(a-m) := by dsimp [c]; field_simp; ring
  have scaled := mul_le_mul_of_nonneg_right hcenter (sq_nonneg (1-s))
  simp only [add_mul, mul_assoc, ← mul_pow, ha, hm] at scaled
  apply le_of_mul_le_mul_right (a := 1-s) _ h1
  change s * (a-m)^2 * (1-s) ≤ ((1-s)*Foundations.Decision.variance p f)*(1-s)
  nlinarith

/-- The KL divergence of a conditional word law from its unconditional law
is at most the logarithm of the inverse success probability. -/
theorem kl_le_log_inv_of_domination {X : Type*} [Fintype X] {p q : X → ℝ}
    (hq : IsProbVec q) {s : ℝ} (hs : 0 < s) (dom : ∀ x, s * q x ≤ p x) :
    kl q p ≤ Real.log (1/s) :=
  SublogLookahead.Foundations.Divergence.kl_le_log_of_le_mul hq (one_div_pos.mpr hs) fun x => by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hs, mul_comm]
    exact dom x

/-- The finite iid source entropy after success conditioning obeys the
variance-and-logarithm bound, with failure probability in the variance factor. -/
theorem successConditionedEntropy : SuccessConditionedEntropy := by
  intro X _ _ _ P _ n s q hs hq dom
  let p (x : Fin n → X) := (tapeLaw P n).real {x}
  let info (a : X) := -Real.log (P.real {a})
  let F (x : Fin n → X) := ∑ i, info (x i)
  have hp : IsProbVec p := isProbVec_measureReal _
  have mean : expectation p F = n * entropy (fun a => P.real {a}) := by
    change Foundations.Decision.mean (tapeLaw P n) (fun x => ∑ i, info (x i)) = _
    rw [Foundations.Decision.mean_pi_sum (fun _ : Fin n => P) (fun _ => info)]
    simp only [Foundations.Decision.mean, info, mul_neg, sum_neg_distrib, entropy_eq_neg_sum,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have var : Foundations.Decision.variance p F = n * ProbabilityTheory.variance info P := by
    rw [Foundations.Decision.variance_eq_variance hp, toMeasure_measureReal]
    have h := ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin n => P) (X := fun _ => info)
      (fun _ => MemLp.of_discrete)
    have hF : (∑ i, fun u : Fin n → X => info (u i)) = F := by
      funext u
      simp [F, Finset.sum_apply]
    rw [hF] at h
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have moments := mean_shift_sq_le_of_domination hp hq hs dom F
  rw [mean, var] at moments
  have gap := Real.le_sqrt_of_sq_le ((le_div_iff₀ hs).mpr (show
      (n * entropy (fun a => P.real {a}) - expectation q F)^2 * s ≤
        (1-s) * (n * ProbabilityTheory.variance info P) by
    nlinarith only [moments]))
  have cross : entropy q + kl q p = expectation q F := by
    rw [entropy_eq_neg_sum, ← sum_neg_distrib, kl, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rcases (hq.nonneg x).eq_or_lt with h | h
    · simp [← h]
    have live : 0 < p x := (mul_pos hs h).trans_le (dom x)
    have factors (i : Fin n) : P.real {x i} ≠ 0 := by
      intro zero
      change 0 < (tapeLaw P n).real {x} at live
      rw [atom_iid P x, prod_eq_zero (mem_univ i) zero] at live
      exact lt_irrefl _ live
    have score : Real.log (p x) = -F x := by
      rw [show p x = ∏ i, P.real {x i} from atom_iid P x, Real.log_prod (fun i _ => factors i)]
      simp [F, info]
    rw [Real.log_div h.ne' live.ne', score]
    ring
  have cost := kl_le_log_inv_of_domination hq hs dom
  change _ - Real.sqrt ((1-s) * (n * ProbabilityTheory.variance info P)/s) - Real.log (1/s) ≤ _
  linarith

/-- For a finite iid word, domination by the unconditional masses gives
the entropy bound with variance penalty equal to the square root of nV/s. -/
theorem iid_entropy_lower_of_domination {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] {n : ℕ} {s : ℝ}
    {q : (Fin n → X) → ℝ} (hs : 0 < s) (hq : IsProbVec q)
    (dom : ∀ x, s * q x ≤ (tapeLaw P n).real {x}) :
    n * entropy (fun a => P.real {a}) -
      Real.sqrt (n * ProbabilityTheory.variance (fun a => -Real.log (P.real {a})) P / s) -
      Real.log (1/s) ≤ entropy q := by
  have hV : 0 ≤ n * ProbabilityTheory.variance (fun a => -Real.log (P.real {a})) P :=
    mul_nonneg (Nat.cast_nonneg _) (ProbabilityTheory.variance_nonneg ..)
  have hpenalty := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_of_le_one_left hV (sub_le_self 1 hs.le)) hs.le)
  linarith [successConditionedEntropy P hs hq dom]

/-- An arbitrary measurable event on the full experiment, including channel
and decoder randomness, induces a word law to which the success-conditioned
entropy bound applies whenever the unconditional word has the iid law. -/
theorem iid_entropy_conditioned_on_event {X Ω : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Ω] (P : Measure X) [IsProbabilityMeasure P]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (word : Ω → Fin n → X)
    (hw : Measurable word) (law : μ.map word = tapeLaw P n)
    (E : Set Ω) (hE : MeasurableSet E) (hs : 0 < μ.real E) :
    n * entropy (fun a => P.real {a}) -
      Real.sqrt ((1-μ.real E) * (n * ProbabilityTheory.variance (fun a => -Real.log (P.real {a})) P) /
        μ.real E) - Real.log (1 / μ.real E) ≤
      entropy (fun x => ((μ[|E]).map word).real {x}) := by
  have := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ)
    ((measureReal_ne_zero_iff (measure_ne_top μ E)).mp hs.ne')
  have : IsProbabilityMeasure ((μ[|E]).map word) :=
    (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).2 inferInstance
  apply successConditionedEntropy P hs (isProbVec_measureReal _)
  intro x
  rw [map_measureReal_apply hw (measurableSet_singleton _), ← law,
    map_measureReal_apply hw (measurableSet_singleton _)]
  have factor : (μ[|E]).real (word ⁻¹' {x}) = (μ.real E)⁻¹ * μ.real (E ∩ word ⁻¹' {x}) := by
    rw [measureReal_def, ProbabilityTheory.cond_apply hE, ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  rw [factor, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  exact measureReal_mono Set.inter_subset_right (measure_ne_top _ _)

end SublogLookahead.InformationTheory.SourceCoding
