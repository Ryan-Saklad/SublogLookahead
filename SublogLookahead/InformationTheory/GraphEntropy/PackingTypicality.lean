module

import SublogLookahead.Foundations.Probability.HoeffdingMeasure
public import SublogLookahead.InformationTheory.GraphEntropy.PackingTypicalityStatement
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-! # Atypical mass for iid graph-packing blocks -/

namespace SublogLookahead.InformationTheory.GraphEntropy

open Finset Filter MeasureTheory ProbabilityTheory
open Foundations.Sequence
open scoped Topology

noncomputable section

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A]

private theorem empiricalPackingTypical_compl_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure A) {n : ℕ} (X : Fin n → Ω → A) (ind : iIndepFun X μ)
    (marginal : ∀ i, MeasurePreserving (X i) μ P) (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ) :
    μ.real {w | (fun i => X i w) ∉ empiricalPackingTypical P n τ} ≤
      2 * (Fintype.card A : ℝ) * Real.exp (-(2 * (n : ℝ) * τ^2)) := by
  let hit (a : A) : A → ℝ := ({a} : Set A).indicator 1
  let h (a : A) (i : Fin n) (w : Ω) := hit a (X i w)
  have hm (a : A) : Measurable (hit a) := measurable_const.indicator (measurableSet_singleton a)
  have hh (a : A) (i : Fin n) : AEMeasurable (h a i) μ :=
    ((hm a).comp (marginal i).measurable).aemeasurable
  have indep (a : A) : iIndepFun (h a) μ := ind.comp (fun _ => hit a) (fun _ => hm a)
  have range (a : A) (i : Fin n) : ∀ᵐ w ∂μ, h a i w ∈ Set.Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun w => by
      by_cases hw : X i w ∈ ({a} : Set A) <;> simp [h, hit, Set.indicator, hw]
  have mean (a : A) (i : Fin n) : (∫ w, h a i w ∂μ) = P.real {a} := by
    change (∫ w, hit a (X i w) ∂μ) = _
    rw [← integral_map (marginal i).measurable.aemeasurable (hm a).aestronglyMeasurable,
      (marginal i).map_eq]
    exact integral_indicator_one (measurableSet_singleton a)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have key := Foundations.Probability.measureReal_exists_abs_mean_sub_ge_le (μ := μ) (Y := h)
    indep hh (lo := 0) (hi := 1) range hτ.le
  simp only [Fintype.card_fin, mean, sum_const, card_univ, nsmul_eq_mul, sub_zero, one_pow,
    div_one, ne_eq, hnR, not_false_eq_true, mul_div_cancel_left₀] at key
  refine (measureReal_mono fun w hw => ?_).trans (key.trans_eq (by congr 2; ring))
  change ¬ ∀ a : A, |(∑ i, h a i w) / (n : ℝ) - P.real {a}| ≤ τ at hw
  obtain ⟨a, ha⟩ := not_forall.mp hw
  exact ⟨a, (lt_of_not_ge ha).le⟩

theorem empiricalPackingTypical_tape_projection_compl_le : EmpiricalPackingTypicality := by
  intro U A _ _ _ _ ν _ value hm N n select hs hn τ hτ
  let X (i : Fin n) (w : Fin N → U) := value (w (select i))
  have ind : iIndepFun X (tapeLaw ν N) :=
    ((tapeLaw_iIndepFun ν N).precomp hs).comp (fun _ => value) (fun _ => hm)
  have marg (i : Fin n) : MeasurePreserving (X i) (tapeLaw ν N) (ν.map value) := by
    have valueMap : MeasurePreserving value ν (ν.map value) := ⟨hm, rfl⟩
    exact valueMap.comp (measurePreserving_tape_eval ν (select i))
  exact empiricalPackingTypical_compl_bound (tapeLaw ν N) (ν.map value) X ind marg hn hτ

/-- The ordinary iid block law assigns exponentially small total mass to
atypical words. -/
theorem empiricalPackingTypical_compl_le (P : Measure A) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ) :
    (tapeLaw P n).real (empiricalPackingTypical P n τ)ᶜ ≤
      2 * (Fintype.card A : ℝ) * Real.exp (-(2 * (n : ℝ) * τ^2)) := by
  exact empiricalPackingTypical_compl_bound (tapeLaw P n) P
    (fun i w => w i) (tapeLaw_iIndepFun P n) (measurePreserving_tape_eval P) hn hτ

/-- The exponential atypical-mass bound vanishes along any diverging
block-length sequence. -/
theorem tendsto_empiricalPackingTypical_bound (A : Type*) [Fintype A]
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n : ℕ => 2 * (Fintype.card A : ℝ) *
      Real.exp (-(2 * (n : ℝ) * τ^2))) atTop (𝓝 0) := by
  have lin : Tendsto (fun n : ℕ => (2 * τ^2) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity : 0 < (2 : ℝ) * τ^2) tendsto_natCast_atTop_atTop
  have exp := (Real.tendsto_exp_neg_atTop_nhds_zero.comp lin).const_mul (2 * (Fintype.card A : ℝ))
  simp only [mul_zero] at exp
  simpa only [Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using exp

/-- At any fixed positive tolerance, atypical mass tends to zero as block
length tends to infinity. -/
theorem tendsto_empiricalPackingTypical_compl (P : Measure A) [IsProbabilityMeasure P]
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n : ℕ => (tapeLaw P n).real (empiricalPackingTypical P n τ)ᶜ)
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (tendsto_empiricalPackingTypical_bound A hτ)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact empiricalPackingTypical_compl_le P hn hτ

/-- If total tilted atypical mass is bounded by the sum of the iid bounds
divided by a fixed positive success-probability floor, its per-letter cost
vanishes. Full early blocks occupy at most the total length. -/
theorem tendsto_normalized_empiricalPackingTypical_cost (A : Type*) [Fintype A]
    (blocks early : ℕ → ℕ) (mass : ℕ → ℝ) {τ ε : ℝ}
    (hτ : 0 < τ) (hε : 0 < ε) (growth : Tendsto early atTop atTop)
    (volume : ∀ᶠ n : ℕ in atTop, blocks n * early n ≤ n)
    (nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ mass n)
    (bound : ∀ᶠ n : ℕ in atTop, mass n ≤
      (blocks n : ℝ) * (2 * (Fintype.card A : ℝ) * Real.exp (-(2 * (early n : ℝ) * τ^2))) / ε) :
    Tendsto (fun n : ℕ => (early n : ℝ) * mass n / (n : ℝ)) atTop (𝓝 0) := by
  let a (n : ℕ) := 2 * (Fintype.card A : ℝ) * Real.exp (-(2 * (early n : ℝ) * τ^2))
  have vanish : Tendsto (fun n => a n / ε) atTop (𝓝 0) := by
    simpa only [zero_div, Function.comp_def, a] using
      ((tendsto_empiricalPackingTypical_bound A hτ).comp growth).div_const ε
  refine squeeze_zero' (nonneg.mono fun n h =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) h) (Nat.cast_nonneg _)) ?_ vanish
  filter_upwards [volume, bound, eventually_gt_atTop (0 : ℕ)] with n hv hb hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hprod : (early n : ℝ) * (blocks n : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by simpa only [Nat.mul_comm] using hv : early n * blocks n ≤ n)
  calc
    _ ≤ (early n : ℝ) * ((blocks n : ℝ) * a n / ε) / (n : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) hnR.le
    _ = ((early n : ℝ) * (blocks n : ℝ) / (n : ℝ)) * (a n / ε) := by ring
    _ ≤ 1 * (a n / ε) := mul_le_mul_of_nonneg_right ((div_le_one hnR).mpr hprod)
      (div_nonneg (by dsimp [a]; positivity) hε.le)
    _ = _ := one_mul _

/-- An eventual per-early-letter log packing bound also bounds the
normalized log packing contribution of all full blocks. -/
theorem eventually_normalized_packingLog_le (blocks early size : ℕ → ℕ) {C : ℝ}
    (hC : 0 ≤ C) (growth : Tendsto early atTop atTop)
    (volume : ∀ᶠ n : ℕ in atTop, blocks n * early n ≤ n)
    (packing : ∀ᶠ e : ℕ in atTop, Real.log (size e : ℝ) ≤ (e : ℝ) * C) :
    ∀ᶠ n : ℕ in atTop,
      (blocks n : ℝ) * Real.log (size (early n) : ℝ) / (n : ℝ) ≤ C := by
  filter_upwards [volume, growth.eventually packing, eventually_gt_atTop (0 : ℕ)] with n hv hp hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (div_le_iff₀ hnR).mpr
  calc
    _ ≤ (blocks n : ℝ) * ((early n : ℝ) * C) :=
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
    _ = ((blocks n : ℝ) * (early n : ℝ)) * C := (mul_assoc _ _ _).symm
    _ ≤ (n : ℝ) * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hC
    _ = _ := mul_comm _ _

end

end SublogLookahead.InformationTheory.GraphEntropy
