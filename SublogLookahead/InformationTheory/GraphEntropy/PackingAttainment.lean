module

public import SublogLookahead.InformationTheory.GraphEntropy.KornerEntropy
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! The packing formula for graph entropy attains its infimum. Working with
the weighted product extends the optimization continuously to the entire
closed vertex packing polytope, including vectors with zero coordinates. -/
open SublogLookahead.Foundations.Probability (IsFullSupportMeasure isFullSupportMeasure_iff_real_pos)
namespace SublogLookahead.InformationTheory.GraphEntropy

open MeasureTheory Set
noncomputable section

variable {V : Type*} [Fintype V] [MeasurableSpace V]

/-- Continuous objective whose positive values reverse the order of packing losses. -/
private def productObjective (P : Measure V) (a : V → ℝ) : ℝ :=
  ∏ v, (a v) ^ (P.real {v})

private theorem product_pos (P : Measure V) {a : V → ℝ} (ha : ∀ v, 0 < a v) :
    0 < productObjective P a :=
  Finset.prod_pos fun v _ => Real.rpow_pos_of_pos (ha v) _

private theorem log_product (P : Measure V) {a : V → ℝ} (ha : ∀ v, 0 < a v) :
    Real.logb 2 (productObjective P a) = _root_.SublogLookahead.Foundations.Decision.mean P (fun v => Real.logb 2 (a v)) := by
  rw [productObjective, Real.logb_prod _ _ (fun v _ => (Real.rpow_pos_of_pos (ha v) _).ne')]
  exact Finset.sum_congr rfl fun v _ => Real.logb_rpow_eq_mul_logb_of_pos (ha v)

/-- For a compact set of nonnegative packing vectors with a strictly positive
competitor, the maximum weighted product is positive, and has no zero coordinate
when every source symbol has positive mass. -/
private theorem compact_minimum (P : Measure V) (pPos : IsFullSupportMeasure P) [IsFiniteMeasure P]
    (K : Set (V → ℝ)) (compact : IsCompact K)
    (nonneg : ∀ a ∈ K, ∀ v, 0 ≤ a v) (competitor : ∃ a ∈ K, ∀ v, 0 < a v) :
    ∃ a ∈ K, (∀ v, 0 < a v) ∧ ∀ b ∈ K, (∀ v, 0 < b v) →
      -_root_.SublogLookahead.Foundations.Decision.mean P (fun v => Real.logb 2 (a v)) ≤
      -_root_.SublogLookahead.Foundations.Decision.mean P (fun v => Real.logb 2 (b v)) := by
  have pPos := isFullSupportMeasure_iff_real_pos.mp pPos
  obtain ⟨u, hu, up⟩ := competitor
  have continuousObjective : Continuous (productObjective P) :=
    continuous_finsetProd _ fun v _ =>
      (Real.continuous_rpow_const (pPos v).le).comp (continuous_apply v)
  obtain ⟨a, ha, hmax⟩ := compact.exists_isMaxOn ⟨u, hu⟩ continuousObjective.continuousOn
  have pos : 0 < productObjective P a := (product_pos P up).trans_le (hmax hu)
  have ap (v : V) : 0 < a v := by
    refine (nonneg a ha v).lt_of_ne' ?_
    intro h
    exact pos.ne' (Finset.prod_eq_zero (Finset.mem_univ v)
      (by rw [h, Real.zero_rpow (pPos v).ne']))
  refine ⟨a, ha, ap, fun b hb bp => ?_⟩
  apply neg_le_neg
  rw [← log_product P bp, ← log_product P ap]
  exact Real.logb_le_logb_of_le (by norm_num) (product_pos P bp) (hmax hb)

variable [MeasurableSingletonClass V]

/-- A feasible vector with strictly positive coordinates realizes Körner's
packing formula on every finite full-support source law. -/
theorem entropy_attained (G : SimpleGraph V) (P : Measure V) [IsProbabilityMeasure P]
    (pos : IsFullSupportMeasure P) :
    ∃ a ∈ _root_.SublogLookahead.InformationTheory.GraphEntropy.vertexPolytope G, (∀ v, 0 < a v) ∧ _root_.SublogLookahead.InformationTheory.GraphEntropy.loss P a = _root_.SublogLookahead.InformationTheory.GraphEntropy.graphEntropy G P := by
  obtain ⟨a, ha, ap, hmin⟩ := compact_minimum P pos (_root_.SublogLookahead.InformationTheory.GraphEntropy.vertexPolytope G)
    ((_root_.SublogLookahead.InformationTheory.GraphEntropy.indicators_finite G).isCompact_convexHull ℝ)
    (fun x hx v => (_root_.SublogLookahead.InformationTheory.GraphEntropy.coordinate_bounds hx v).1)
    (_root_.SublogLookahead.InformationTheory.GraphEntropy.positive_feasible G P pos)
  have least : IsLeast (_root_.SublogLookahead.InformationTheory.GraphEntropy.scores G P) (_root_.SublogLookahead.InformationTheory.GraphEntropy.loss P a) := by
    refine ⟨⟨a, ha, ap, rfl⟩, ?_⟩
    rintro _ ⟨b, hb, bp, rfl⟩
    exact hmin b hb bp
  exact ⟨a, ha, ap, least.csInf_eq.symm⟩

end
end SublogLookahead.InformationTheory.GraphEntropy
