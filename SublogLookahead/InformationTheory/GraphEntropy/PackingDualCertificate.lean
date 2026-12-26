module

public import SublogLookahead.InformationTheory.GraphEntropy.PackingAttainment
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section


/-! The independent-set inequalities at an optimal graph-entropy packing. -/

namespace SublogLookahead.InformationTheory.GraphEntropy

open MeasureTheory Finset Set
open Foundations.Decision (mean)

/-- At an optimal packing for Körner entropy, the source masses divided by the
packing coordinates sum to at most one on every independent set. -/
theorem entropy_packing_independent_weight_le_one {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V)
    (P : Measure V) [IsProbabilityMeasure P]
    {a : V → ℝ} (ha : a ∈ vertexPolytope G) (positive : ∀ v, 0 < a v)
    (optimal : loss P a = graphEntropy G P) (S : Finset V) (hind : G.IsIndepSet (S : Set V)) :
    ∑ v ∈ S, P.real {v} / a v ≤ 1 := by
  classical
  let b := indicatorVec S
  have hb : b ∈ vertexPolytope G := subset_convexHull ℝ (indicators G) ⟨S, hind, rfl⟩
  let path (t : ℝ) (v : V) := a v + t * (b v - a v)
  let f (t : ℝ) := -∑ v, P.real {v} * Real.log (path t v)
  let u : Set ℝ := Icc 0 (1/2)
  have start : path 0 = a := by ext v; simp [path]
  have logtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have changeUnit (t : ℝ) : loss P (path t) * Real.log 2 = f t := by
    unfold loss mean f Real.logb
    rw [neg_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    rw [mul_assoc, div_mul_cancel₀ _ logtwo.ne']
  have minimum : IsMinOn f u 0 := by
    intro t ht
    have ht₀ : 0 ≤ t := ht.1
    have ht₁ : 0 < 1-t := by linarith [ht.2]
    have eq : path t = (1-t) • a + t • b := by
      ext v
      simp only [path, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have inside : path t ∈ vertexPolytope G := by
      rw [eq]
      exact (convex_convexHull ℝ (indicators G)) ha hb ht₁.le ht₀ (by ring)
    have pos (v : V) : 0 < path t v := by
      rw [eq]
      exact add_pos_of_pos_of_nonneg (mul_pos ht₁ (positive v))
        (mul_nonneg ht₀ (coordinate_bounds hb v).1)
    change f 0 ≤ f t
    rw [← changeUnit 0, ← changeUnit t, start, optimal]
    exact mul_le_mul_of_nonneg_right (csInf_le (scores_bounded G P) ⟨_, inside, pos, rfl⟩) logtwo.le
  have deriv : HasDerivAt f (-(∑ v, P.real {v} * ((b v-a v)/a v))) 0 := by
    apply HasDerivAt.neg
    apply HasDerivAt.fun_sum
    intro v _
    have hp : HasDerivAt (fun t : ℝ => path t v) (b v-a v) 0 := by
      simpa only [path, id_eq, one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const (b v-a v)).const_add (a v)
    have h := (hp.log (by rw [start]; exact (positive v).ne')).const_mul (P.real {v})
    simpa [start, div_eq_mul_inv] using h
  have segmentIn : segment ℝ (0 : ℝ) (1/2) ⊆ u := by
    rw [segment_eq_Icc (by norm_num : (0:ℝ) ≤ 1/2)]
  have tangent := sub_mem_posTangentConeAt_of_segment_subset segmentIn
  have der_nonneg := minimum.isLocalMinOn.hasFDerivWithinAt_nonneg
    deriv.hasFDerivAt.hasFDerivWithinAt tangent
  have diff (v : V) :
      P.real {v} * ((b v-a v)/a v) = b v * (P.real {v}/a v) - P.real {v} := by
    field_simp [(positive v).ne']
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, sub_zero] at der_nonneg
  simp_rw [diff, Finset.sum_sub_distrib, sum_measureReal_singleton, Finset.coe_univ,
    probReal_univ] at der_nonneg
  have bound : (∑ v, b v * (P.real {v}/a v)) ≤ 1 := by linarith
  simpa [b, indicatorVec, ite_mul, ← Finset.sum_filter] using bound

end SublogLookahead.InformationTheory.GraphEntropy
