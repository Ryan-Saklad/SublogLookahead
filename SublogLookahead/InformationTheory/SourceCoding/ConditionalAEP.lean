module

import SublogLookahead.Foundations.Probability.ProductMeasureCore
public import SublogLookahead.InformationTheory.SourceCoding.ProductSelfInformation
public import SublogLookahead.Foundations.Sequence.NoiseTape
public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-! Conditional information density and the finite iid asymptotic equipartition
property for a joint source. Null atoms are allowed. -/

namespace SublogLookahead.InformationTheory.SourceCoding

open SublogLookahead.Foundations.Sequence (tapeLaw)
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

noncomputable section
variable {X Z A : Type*} [Fintype X] [Fintype Z] [Fintype A]
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace A]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Z] [MeasurableSingletonClass A]

abbrev sideLaw (μ : Measure (X × Z)) := μ.map Prod.fst
def condProb (μ : Measure (X × Z)) (x : X) (z : Z) : ℝ :=
  μ.real {(x,z)} / (sideLaw μ).real {x}
def info (μ : Measure (X × Z)) (a : X × Z) : ℝ := -Real.logb 2 (condProb μ a.1 a.2)
def Hbits (μ : Measure (X × Z)) : ℝ := ∫ a, info μ a ∂μ
abbrev totalInfo (μ : Measure (X × Z)) {n : ℕ} (u : Fin n → X × Z) := ∑ i, info μ (u i)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem atom_iid (μ : Measure A) [IsProbabilityMeasure μ] {n : ℕ} (u : Fin n → A) :
    (tapeLaw μ n).real {u} = ∏ i, μ.real {u i} :=
  Foundations.Probability.measureReal_tapeLaw_singleton μ u

omit [Fintype X] [Fintype Z] [MeasurableSingletonClass Z] in
theorem joint_atom_le_side (μ : Measure (X × Z)) [IsProbabilityMeasure μ] (x : X) (z : Z) :
    μ.real {(x,z)} ≤ (sideLaw μ).real {x} := by
  rw [map_measureReal_apply measurable_fst (measurableSet_singleton _)]
  exact measureReal_mono (Set.singleton_subset_iff.mpr rfl)

omit [Fintype X] [Fintype Z] [MeasurableSingletonClass Z] in
theorem Hbits_nonneg (μ : Measure (X × Z)) [IsProbabilityMeasure μ] : 0 ≤ Hbits μ := by
  apply integral_nonneg
  intro u
  apply neg_nonneg.mpr
  apply Real.logb_nonpos (by norm_num) (div_nonneg measureReal_nonneg measureReal_nonneg)
  exact div_le_one_of_le₀ (joint_atom_le_side μ _ _) measureReal_nonneg

omit [Fintype X] [Fintype Z] [MeasurableSingletonClass Z] in
theorem joint_atom_factor (μ : Measure (X × Z)) [IsProbabilityMeasure μ] (x : X) (z : Z) :
    μ.real {(x,z)} = (sideLaw μ).real {x} * condProb μ x z := by
  unfold condProb
  by_cases h : (sideLaw μ).real {x} = 0
  · simp [h]; exact le_antisymm ((joint_atom_le_side μ x z).trans_eq h) measureReal_nonneg
  · field_simp

/-- The information-density mean agrees with the usual average of the
finite conditional fiber entropies, including null marginal atoms. -/
theorem Hbits_eq_fiber_sum (μ : Measure (X × Z)) [IsProbabilityMeasure μ] :
    Hbits μ = ∑ x, (sideLaw μ).real {x} *
      (- ∑ z, condProb μ x z * Real.logb 2 (condProb μ x z)) := by
  classical
  rw [Hbits, integral_fintype (μ := μ) (f := info μ) .of_finite, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [smul_eq_mul, joint_atom_factor μ x z, info]
  ring

omit [Fintype X] in
/-- The side marginal of an atom is the sum of the joint atoms above it. -/
theorem sideLaw_real_eq_sum (μ : Measure (X × Z)) [IsFiniteMeasure μ] (x : X) :
    (sideLaw μ).real {x} = ∑ z, μ.real {(x, z)} := by
  classical
  rw [map_measureReal_apply measurable_fst (measurableSet_singleton _)]
  have h := sum_measureReal_singleton (μ := μ) (Finset.univ.map ⟨fun z : Z => (x, z), fun a b h => (Prod.ext_iff.mp h).2⟩)
  rw [Finset.sum_map] at h
  refine Eq.trans ?_ h.symm
  congr 1
  ext ⟨a, b⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_map, Finset.coe_univ,
    Set.image_univ, Set.mem_range]
  constructor
  · rintro rfl; exact ⟨b, rfl⟩
  · rintro ⟨y, hy⟩; exact (congrArg Prod.fst hy).symm

/-- Bridge to the shared vocabulary: the mean conditional information in bits is the
conditional entropy in bits of the joint atom table `(x, z) ↦ μ {(x, z)}`. -/
theorem Hbits_eq_conditionalEntropyBits (μ : Measure (X × Z)) [IsProbabilityMeasure μ] :
    Hbits μ = Foundations.Divergence.conditionalEntropyBits (fun x z => μ.real {(x, z)}) := by
  rw [Hbits_eq_fiber_sum, Foundations.Divergence.conditionalEntropyBits,
    Foundations.Divergence.conditionalEntropy, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← sideLaw_real_eq_sum, Finset.sum_div, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases (measureReal_nonneg : 0 ≤ (sideLaw μ).real {x}).eq_or_lt with h0 | hpos
  · have hz : μ.real {(x, z)} = 0 :=
      le_antisymm ((joint_atom_le_side μ x z).trans_eq h0.symm) measureReal_nonneg
    simp [hz, ← h0]
  · have hinv : Real.log ((sideLaw μ).real {x} / μ.real {(x, z)}) =
        -Real.log (μ.real {(x, z)} / (sideLaw μ).real {x}) := by
      rw [← Real.log_inv, inv_div]
    rw [condProb, hinv, Real.logb]
    field_simp

omit [Fintype X] [Fintype Z] [MeasurableSingletonClass Z] in
theorem atom_block_factor (μ : Measure (X × Z)) [IsProbabilityMeasure μ] {n : ℕ}
    (u : Fin n → X × Z) :
    (tapeLaw μ n).real {u} = (tapeLaw (sideLaw μ) n).real {fun i => (u i).1} *
      ∏ i, condProb μ (u i).1 (u i).2 := by
  rw [atom_iid, atom_iid, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => joint_atom_factor μ _ _

omit [Fintype X] [Fintype Z] [MeasurableSingletonClass X] [MeasurableSingletonClass Z] in
theorem rpow_neg_totalInfo (μ : Measure (X × Z)) [IsProbabilityMeasure μ] {n : ℕ}
    (u : Fin n → X × Z) (h : ∀ i, 0 < condProb μ (u i).1 (u i).2) :
    (2:ℝ) ^ (-totalInfo μ u) = ∏ i, condProb μ (u i).1 (u i).2 := by
  simp only [totalInfo, info, Finset.sum_neg_distrib, neg_neg]
  rw [Real.rpow_sum_of_pos (by norm_num)]
  exact Finset.prod_congr rfl fun i _ => Real.rpow_logb (by norm_num) (by norm_num) (h i)

theorem deviation (μ : Measure (X × Z)) [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (tapeLaw μ n).real
      {u | (n:ℝ)*δ ≤ |totalInfo μ u - (n:ℝ)*Hbits μ|}) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (g := fun n : ℕ => (variance (info μ) μ / δ^2) / n)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    let S : (Fin n → X × Z) → ℝ := totalInfo μ
    have hmean : (∫ u, S u ∂tapeLaw μ n) = (n:ℝ)*Hbits μ := by
      rw [← _root_.SublogLookahead.Foundations.Decision.mean_eq_integral]
      change _root_.SublogLookahead.Foundations.Decision.mean (tapeLaw μ n) (fun u => ∑ i, info μ (u i)) = _
      rw [_root_.SublogLookahead.Foundations.Decision.mean_pi_sum (fun _ : Fin n => μ) (fun _ => info μ)]
      simp [_root_.SublogLookahead.Foundations.Decision.mean_eq_integral, Hbits]
    have hvar : variance S (tapeLaw μ n) = (n:ℝ)*variance (info μ) μ := by
      have h := variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => info μ)
        (fun _ => MemLp.of_discrete)
      have hS : (∑ i, fun u : Fin n → X × Z => info μ (u i)) = S := by
        funext u; simp [S, totalInfo, Finset.sum_apply]
      rw [hS] at h
      simpa using h
    have hc := meas_ge_le_variance_div_sq (μ := tapeLaw μ n) (X := S) MemLp.of_discrete
      (c := (n:ℝ)*δ) (mul_pos hn' hδ)
    rw [hmean] at hc
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hc).trans ?_
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg ..) (sq_nonneg _)), hvar]
    exact le_of_eq (by field_simp)
  · exact tendsto_const_div_atTop_nhds_zero_nat _

end

/-- Conditioning on a constant leaves the joint entropy in bits. -/
theorem Hbits_const_eq_bits {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) [IsProbabilityMeasure μ] :
    Hbits (μ.map (fun a => ((), a))) = bits μ := by
  let ν := μ.map fun a => ((), a)
  have atom (a : A) : ν.real {((), a)} = μ.real {a} := by
    have hf : Measurable (fun a : A => ((), a)) := measurable_const.prodMk measurable_id
    rw [show ν = μ.map (fun a => ((), a)) from rfl, map_measureReal_apply hf (measurableSet_singleton _)]
    congr 1
    ext t
    simp
  have marginal : (sideLaw ν).real {()} = 1 := by
    rw [sideLaw_real_eq_sum]
    simp [atom]
  change Hbits ν = bits μ
  rw [Hbits_eq_fiber_sum, bits_def]
  simp [condProb, marginal, atom]

end SublogLookahead.InformationTheory.SourceCoding
