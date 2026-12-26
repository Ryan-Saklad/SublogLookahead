module

public import SublogLookahead.Foundations.Divergence.Entropy
public import SublogLookahead.Foundations.Sequence.NoiseTape
import SublogLookahead.Foundations.Probability.HoeffdingMeasure
import SublogLookahead.Foundations.Probability.ProductMeasureCore
import SublogLookahead.InformationTheory.SourceCoding.ConditionalAEP

@[expose] public section

/-! # Geometric tail bound for heavy iid atoms -/

namespace SublogLookahead.Systems.Logging

open Finset Filter MeasureTheory ProbabilityTheory
open SublogLookahead.Foundations.Divergence (entropyBits)
open SublogLookahead.Foundations.Sequence (tapeLaw tapeLaw_iIndepFun)
open SublogLookahead.InformationTheory.SourceCoding (atom_iid)

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The probability of an iid word with mass greater than 2 raised to minus
its entropy threshold decreases geometrically, including for laws with null
atoms. -/
theorem iid_heavy_atom_geometric_bound (P : Measure X) [IsProbabilityMeasure P]
    {δ : ℝ} (hδ : 0 < δ) : ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ n : ℕ,
      (tapeLaw P n).real {s | (2 : ℝ)^(-(n : ℝ) * (entropyBits (fun x => P.real {x}) - δ)) <
        (tapeLaw P n).real {s}} ≤ b^n := by
  let score (x : X) := -Real.logb 2 (P.real {x})
  let H := entropyBits (fun x => P.real {x})
  let B := (∑ x, |score x|) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have mean : (∫ x, score x ∂P) = H := by
    rw [integral_fintype (f := score) .of_finite]
    simp only [H, score, entropyBits, ← sum_neg_distrib, smul_eq_mul, mul_neg]
  let c := 2 * δ^2 / B^2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨Real.exp (-c), (Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc), fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let S (i : Fin n) (s : Fin n → X) := score (s i)
  have ms : Measurable score := measurable_of_finite _
  have bounded (i : Fin n) : ∀ᵐ s ∂tapeLaw P n, S i s ∈ Set.Icc 0 B := by
    apply Eventually.of_forall
    intro s
    refine ⟨neg_nonneg.mpr (Real.logb_nonpos (by norm_num) measureReal_nonneg measureReal_le_one), ?_⟩
    exact ((le_abs_self (score (s i))).trans (single_le_sum (fun x _ => abs_nonneg (score x))
      (mem_univ (s i)))).trans (le_add_of_nonneg_right zero_le_one)
  have hmean (i : Fin n) : (∫ s, S i s ∂tapeLaw P n) = H := by
    simp [S, tapeLaw, integral_comp_eval (μ := fun _ : Fin n => P) ms.aestronglyMeasurable, mean]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have tail := SublogLookahead.Foundations.Probability.measureReal_sum_sub_integral_le_neg_le
    (μ := tapeLaw P n) (s := Finset.univ) (X := S) (a := fun _ => 0) (b := fun _ => B)
    (iIndepFun_pi fun _ => ms.aemeasurable)
    (fun i => (ms.comp (measurable_pi_apply i)).aemeasurable)
    (fun i _ => bounded i) (show 0 ≤ (n : ℝ) * δ by positivity)
  apply le_trans (b := (tapeLaw P n).real {s | ∑ i, (S i s - ∫ u, S i u ∂tapeLaw P n) ≤ -((n : ℝ) * δ)})
  · apply measureReal_mono (h₂ := measure_ne_top _ _)
    intro s hs
    change (2 : ℝ)^(-(n : ℝ) * (H - δ)) < (tapeLaw P n).real {s} at hs
    have hp := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).trans hs
    have live (i : Fin n) : P.real {s i} ≠ 0 := by
      intro h
      rw [atom_iid P s, prod_eq_zero (mem_univ i) h] at hp
      exact lt_irrefl _ hp
    have log := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num) _) hs
    rw [Real.logb_rpow (by norm_num) (by norm_num), atom_iid P s, Real.logb_prod _ _ (fun i _ => live i)] at log
    change ∑ i, (score (s i) - ∫ u, S i u ∂tapeLaw P n) ≤ -((n : ℝ) * δ)
    simp_rw [hmean, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, score, sum_neg_distrib]
    linarith
  · apply tail.trans_eq
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [sub_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, c]
    field_simp

end SublogLookahead.Systems.Logging
