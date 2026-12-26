module

public import SublogLookahead.InformationTheory.GraphEntropy.ChromaticEntropy
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

/-! The vertex-packing formulation of Körner's graph entropy. For a
positive-support source, a zero coordinate has infinite coding
loss. Taking the real-valued infimum over strictly positive packings excludes
exactly those infinite-loss points. The compact attainment argument is separate. -/
open SublogLookahead.Foundations.Probability (IsFullSupportMeasure isFullSupportMeasure_iff_real_pos)
namespace SublogLookahead.InformationTheory.GraphEntropy

open MeasureTheory

noncomputable section
variable {V : Type*}

open scoped Classical in
def indicatorVec (s : Finset V) (v : V) : ℝ := if v ∈ s then 1 else 0

/-- `indicatorVec s` is Mathlib's indicator of `s` with value `1`. -/
theorem indicatorVec_eq_indicator (s : Finset V) : indicatorVec s = Set.indicator (↑s) 1 := by
  funext v
  by_cases h : v ∈ s <;> simp [indicatorVec, Set.indicator, h]

def indicators (G : SimpleGraph V) : Set (V → ℝ) :=
  {a | ∃ s : Finset V, G.IsIndepSet (s : Set V) ∧ a = indicatorVec s}

def vertexPolytope (G : SimpleGraph V) : Set (V → ℝ) := convexHull ℝ (indicators G)

variable [Fintype V]

theorem indicators_finite (G : SimpleGraph V) : (indicators G).Finite := by
  apply (Set.finite_range (indicatorVec (V := V))).subset
  rintro _ ⟨s, _, rfl⟩
  exact Set.mem_range_self s

omit [Fintype V] in
theorem coordinate_bounds {G : SimpleGraph V} {a : V → ℝ}
    (ha : a ∈ vertexPolytope G) (v : V) : 0 ≤ a v ∧ a v ≤ 1 := by
  apply (convexHull_min (t := {f : V → ℝ | 0 ≤ f v ∧ f v ≤ 1}) _ _ ha)
  · rintro _ ⟨s, _, rfl⟩
    simp only [Set.mem_ofPred_eq, indicatorVec]
    split <;> norm_num
  · exact (convex_halfSpace_ge (LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) v).isLinear 0).inter
      (convex_halfSpace_le (LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) v).isLinear 1)

variable [MeasurableSpace V]
def loss (P : Measure V) (a : V → ℝ) : ℝ := -_root_.SublogLookahead.Foundations.Decision.mean P fun v => Real.logb 2 (a v)
def scores (G : SimpleGraph V) (P : Measure V) : Set ℝ :=
  {r | ∃ a ∈ vertexPolytope G, (∀ v, 0 < a v) ∧ loss P a = r}
def graphEntropy (G : SimpleGraph V) (P : Measure V) : ℝ := sInf (scores G P)

theorem scores_bounded (G : SimpleGraph V) (P : Measure V) : BddBelow (scores G P) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨a, ha, pos, rfl⟩
  apply neg_nonneg.mpr
  exact Finset.sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg
    (Real.logb_nonpos (by norm_num) (pos v).le (coordinate_bounds ha v).2)

omit [Fintype V] [MeasurableSpace V] in
theorem vertexPolytope_anti {G H : SimpleGraph V} (h : G ≤ H) :
    vertexPolytope H ⊆ vertexPolytope G := by
  apply convexHull_mono
  rintro a ⟨s, ind, rfl⟩
  refine ⟨s, ?_, rfl⟩
  exact fun x hx y hy ne e =>
    (ind hx hy ne) (h e)

variable [MeasurableSingletonClass V]

/-- A proper coloring supplies a convex combination of independent-set
indicators. Select the class of a randomly drawn vertex; the coordinate at v
is then exactly the probability assigned to v's color. -/
theorem coloring_feasible {β : Type*} (G : SimpleGraph V) (P : Measure V)
    [IsProbabilityMeasure P] (c : G.Coloring β) :
    (fun v => P.real {u | c u = c v}) ∈ vertexPolytope G := by
  classical
  let fiber (v : V) := Finset.univ.filter (fun u : V => c u = c v)
  have mem (v : V) : indicatorVec (fiber v) ∈ vertexPolytope G := by
    apply subset_convexHull ℝ (indicators G)
    exact ⟨fiber v, by simpa [fiber, SimpleGraph.Coloring.colorClass]
      using c.isIndepSet_colorClass (c v), rfl⟩
  have h := (convex_convexHull ℝ (indicators G)).sum_mem (t := Finset.univ)
    (w := fun v => P.real {v}) (fun _ _ => measureReal_nonneg) (by simp) (fun v _ => mem v)
  change _ ∈ convexHull ℝ (indicators G)
  convert h using 1
  funext v
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, indicatorVec,
    mul_ite, mul_one, mul_zero, Finset.sum_ite, fiber, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.sum_const_zero, add_zero]
  rw [sum_measureReal_singleton]
  apply congrArg P.real
  ext u
  simp [eq_comm]

theorem positive_feasible (G : SimpleGraph V) (P : Measure V) [IsProbabilityMeasure P]
    (pos : IsFullSupportMeasure P) : ∃ a ∈ vertexPolytope G, ∀ v, 0 < a v := by
  have pos := isFullSupportMeasure_iff_real_pos.mp pos
  exact
    ⟨_, coloring_feasible G P G.selfColoring, fun v =>
      (pos v).trans_le (measureReal_mono (Set.singleton_subset_iff.mpr rfl))⟩

theorem scores_nonempty (G : SimpleGraph V) (P : Measure V) [IsProbabilityMeasure P]
    (pos : IsFullSupportMeasure P) : (scores G P).Nonempty := by
  have pos := isFullSupportMeasure_iff_real_pos.mp pos
  obtain ⟨a, ha, hp⟩ := positive_feasible G P (isFullSupportMeasure_iff_real_pos.mpr pos)
  exact ⟨_, a, ha, hp, rfl⟩

theorem entropy_mono {G H : SimpleGraph V} (h : G ≤ H) (P : Measure V) [IsProbabilityMeasure P]
    (pos : IsFullSupportMeasure P) : graphEntropy G P ≤ graphEntropy H P := by
  have pos := isFullSupportMeasure_iff_real_pos.mp pos
  apply le_csInf (scores_nonempty H P (isFullSupportMeasure_iff_real_pos.mpr pos))
  rintro y ⟨a, ha, hp, hy⟩
  exact csInf_le (scores_bounded G P) ⟨a, vertexPolytope_anti h ha, hp, hy⟩

theorem entropy_le_partition {β : Type*} (G : SimpleGraph V) (P : Measure V)
    [IsProbabilityMeasure P] (pos : IsFullSupportMeasure P) (c : G.Coloring β) :
    graphEntropy G P ≤ _root_.SublogLookahead.InformationTheory.GraphEntropy.partitionEntropy G P c := by
  have pos := isFullSupportMeasure_iff_real_pos.mp pos
  apply csInf_le (scores_bounded G P)
  exact ⟨_, coloring_feasible G P c, fun v =>
    (pos v).trans_le (measureReal_mono (Set.singleton_subset_iff.mpr rfl)), rfl⟩

theorem entropy_le_chromatic [Nonempty V] (G : SimpleGraph V) (P : Measure V)
    [IsProbabilityMeasure P] (pos : IsFullSupportMeasure P) :
    graphEntropy G P ≤ _root_.SublogLookahead.InformationTheory.GraphEntropy.chromaticEntropy G P := by
  have pos := isFullSupportMeasure_iff_real_pos.mp pos
  obtain ⟨c, hc⟩ := (_root_.SublogLookahead.InformationTheory.GraphEntropy.entropy_minimum G P).1
  rw [← hc, _root_.SublogLookahead.InformationTheory.GraphEntropy.colorEntropy_eq_partitionEntropy]
  exact entropy_le_partition G P (isFullSupportMeasure_iff_real_pos.mpr pos) c

end
end SublogLookahead.InformationTheory.GraphEntropy
