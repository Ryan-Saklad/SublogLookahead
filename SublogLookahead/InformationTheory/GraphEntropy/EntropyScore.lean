module

public import SublogLookahead.InformationTheory.GraphEntropy.PackingDualCertificate

@[expose] public section

/-! An exponential score from the supporting hyperplane at an entropy minimizer.
See Csiszár, Körner, Lovász, Marton and Simonyi, “Entropy splitting for
antiblocking corners and perfect graphs” (1990), Theorem 1 and Lemma 8. -/

namespace SublogLookahead.InformationTheory.GraphEntropy

open MeasureTheory
open Foundations.Probability (IsFullSupportMeasure isFullSupportMeasure_iff_real_pos)
open Foundations.Decision (mean)

/-- Every full-support finite source has a score with mean equal to graph
entropy in nats, at most the ordinary self-information pointwise, whose
exponential integrates to at most one on each independent set. -/
theorem exists_entropy_score {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (P : Measure V) [IsProbabilityMeasure P]
    (hP : IsFullSupportMeasure P) :
    ∃ f : V → ℝ, (∀ v, f v ∈ Set.Icc 0 (-Real.log (P.real {v}))) ∧
      (∀ A : Finset V, G.IsIndepSet (A : Set V) →
        ∑ v ∈ A, P.real {v} * Real.exp (f v) ≤ 1) ∧
      (∑ v, P.real {v} * f v) = Real.log 2 * graphEntropy G P := by
  classical
  obtain ⟨a, ha, pos, optimal⟩ := entropy_attained G P hP
  have pack := entropy_packing_independent_weight_le_one G P ha pos optimal
  refine ⟨fun v => -Real.log (a v), ?_, ?_, ?_⟩
  · intro v
    have single : G.IsIndepSet (({v} : Finset V) : Set V) := by
      intro u hu w hw diff
      exact (diff ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hw).symm)).elim
    have one : P.real {v} / a v ≤ 1 := by simpa using pack {v} single
    have le := (div_le_one (pos v)).mp one
    exact ⟨neg_nonneg.mpr (Real.log_nonpos (pos v).le (coordinate_bounds ha v).2),
      neg_le_neg (Real.log_le_log (isFullSupportMeasure_iff_real_pos.mp hP v) le)⟩
  · intro A independent
    simpa only [Real.exp_neg, Real.exp_log (pos _), div_eq_mul_inv] using pack A independent
  · have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [← optimal, mul_comm]
    simp only [loss, mean, mul_neg, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_assoc, Real.logb, div_mul_cancel₀ _ h2.ne']

/-- Clipping the score at log of the vertex count keeps the exponential
budget, costs at most one nat in mean, and removes the dependence of its
range on the smallest positive source mass. -/
theorem exists_bounded_entropy_score {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (P : Measure V) [IsProbabilityMeasure P]
    (hP : IsFullSupportMeasure P) :
    ∃ g : V → ℝ, (∀ v, g v ∈ Set.Icc 0 (Real.log (Fintype.card V))) ∧
      (∀ A : Finset V, G.IsIndepSet (A : Set V) →
        ∑ v ∈ A, P.real {v} * Real.exp (g v) ≤ 1) ∧
      Real.log 2 * graphEntropy G P ≤ (∑ v, P.real {v} * g v) + 1 := by
  classical
  have : Nonempty V := nonempty_of_isProbabilityMeasure P
  let N := (Fintype.card V : ℝ)
  have hN : 1 ≤ N := by
    dsimp [N]
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  have hN' : 0 < N := lt_of_lt_of_le zero_lt_one hN
  obtain ⟨f, hf, pack, cost⟩ := exists_entropy_score G P hP
  let g (v : V) := min (f v) (Real.log N)
  refine ⟨g, fun v => ⟨le_min (hf v).1 (Real.log_nonneg hN), min_le_right _ _⟩, ?_, ?_⟩
  · intro A ind
    refine le_trans ?_ (pack A ind)
    exact Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (min_le_left _ _)) measureReal_nonneg
  · have each (v : V) : P.real {v} * f v ≤ P.real {v} * g v + N⁻¹ := by
      have hv := isFullSupportMeasure_iff_real_pos.mp hP v
      rcases le_total (f v) (Real.log N) with ok | high
      · unfold g
        rw [min_eq_left ok]
        exact le_add_of_nonneg_right (inv_nonneg.mpr hN'.le)
      have atom : P.real {v} * Real.exp (f v) ≤ 1 := by
        refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hf v).2) hv.le).trans ?_
        rw [Real.exp_neg, Real.exp_log hv, mul_inv_cancel₀ hv.ne']
      unfold g
      rw [min_eq_right high]
      calc
        _ ≤ P.real {v} * (Real.log N + Real.exp (f v - Real.log N)) :=
          mul_le_mul_of_nonneg_left
            (by linarith only [Real.add_one_le_exp (f v - Real.log N)]) hv.le
        _ = P.real {v} * Real.log N + (P.real {v} * Real.exp (f v)) * N⁻¹ := by
          rw [mul_add, Real.exp_sub, Real.exp_log hN', div_eq_mul_inv, mul_assoc]
        _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left (inv_nonneg.mpr hN'.le) atom)
    rw [← cost]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun v _ => each v)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact add_le_add le_rfl (le_of_eq (mul_inv_cancel₀ hN'.ne'))

end SublogLookahead.InformationTheory.GraphEntropy
