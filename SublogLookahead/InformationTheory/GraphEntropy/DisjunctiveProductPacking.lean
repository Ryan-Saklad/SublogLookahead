module

public import SublogLookahead.InformationTheory.GraphEntropy.KornerEntropy

@[expose] public section

/-! A set of tuples separated pairwise by coordinate graph edges is a clique
in the disjunctive product. Products of feasible vertex packings satisfy its
clique inequality, even when the vertex types depend on the coordinate. -/
namespace SublogLookahead.InformationTheory.GraphEntropy


noncomputable section

/-- A vertex packing is the vector of membership probabilities under a finite
mixture of independent sets. -/
theorem exists_independent_set_mixture {V : Type*} {G : SimpleGraph V} {a : V → ℝ}
    (ha : a ∈ _root_.SublogLookahead.InformationTheory.GraphEntropy.vertexPolytope G) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (s : J → Finset V),
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, G.IsIndepSet (s j : Set V)) ∧
      ∀ v, a v = ∑ j, w j * _root_.SublogLookahead.InformationTheory.GraphEntropy.indicatorVec (s j) v := by
  obtain ⟨J, jf, w, z, hw, hsum, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp ha
  choose s hs hz' using hz
  refine ⟨J, jf, w, s, hw, hsum, hs, fun v => ?_⟩
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hz'] using (congrFun he v).symm

theorem product_packing_bound {I Z : Type*} [Fintype I] [Fintype Z] {V : I → Type*}
    (G : ∀ i, SimpleGraph (V i)) (v : ∀ i, Z → V i)
    (separated : ∀ z z', z ≠ z' → ∃ i, (G i).Adj (v i z) (v i z'))
    (a : ∀ i, V i → ℝ) (ha : ∀ i, a i ∈ _root_.SublogLookahead.InformationTheory.GraphEntropy.vertexPolytope (G i)) :
    ∑ z, ∏ i, a i (v i z) ≤ 1 := by
  classical
  choose J jf w s hw hsum hind hval using fun i => exists_independent_set_mixture (ha i)
  let : ∀ i, Fintype (J i) := jf
  have atMost (j : ∀ i, J i) :
      ∑ z, ∏ i, _root_.SublogLookahead.InformationTheory.GraphEntropy.indicatorVec (s i (j i)) (v i z) ≤ 1 := by
    let hit (z : Z) := ∀ i, v i z ∈ s i (j i)
    have val (z : Z) : ∏ i, _root_.SublogLookahead.InformationTheory.GraphEntropy.indicatorVec (s i (j i)) (v i z) = if hit z then 1 else 0 := by
      split_ifs with h
      · exact Finset.prod_eq_one fun i _ => by simp [_root_.SublogLookahead.InformationTheory.GraphEntropy.indicatorVec, h i]
      · obtain ⟨i, hi⟩ := Classical.not_forall.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [_root_.SublogLookahead.InformationTheory.GraphEntropy.indicatorVec, hi])
    simp_rw [val]
    by_cases ex : ∃ z, hit z
    · obtain ⟨z, hz⟩ := ex
      have uniq (y : Z) : hit y ↔ y = z := by
        refine ⟨fun hy => ?_, fun h => h ▸ hz⟩
        by_contra ne
        obtain ⟨i, edge⟩ := separated y z ne
        exact hind i (j i) (hy i) (hz i) edge.ne edge
      simp [uniq]
    · simp [show ∀ z, ¬hit z from fun z h => ex ⟨z,h⟩]
  simp_rw [hval, Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ j : ∀ i, J i, ∏ i, w i (j i) :=
      Finset.sum_le_sum fun j _ => by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (atMost j) (Finset.prod_nonneg fun i _ => hw i (j i))
    _ = 1 := by rw [← Fintype.prod_sum]; simp [hsum]

end
end SublogLookahead.InformationTheory.GraphEntropy
