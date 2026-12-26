module

public import SublogLookahead.InformationTheory.GraphEntropy.TypicalPackingCapacityStatement

@[expose] public section

namespace SublogLookahead.InformationTheory.GraphEntropy

open MeasureTheory Filter Finset

noncomputable section

variable {X : Type*} [Fintype X] [MeasurableSpace X]

/-- An independent set of supported typical words fits in the packing size. -/
theorem card_le_typicalPackingSize {P : Measure X} {e : ℕ} {G : SimpleGraph (Fin e → X)}
    {τ : ℝ} {S : Finset (Fin e → X)}
    (typ : (S : Set _) ⊆ supportedEmpiricalPackingTypical P e τ)
    (ind : G.IsIndepSet (S : Set _)) :
    S.card ≤ typicalPackingSize P G τ := by
  classical
  let T := supportedEmpiricalPackingTypical P e τ
  let emb : {z // z ∈ S} ↪ T :=
    ⟨fun z => ⟨z, typ z.2⟩, fun _ _ h => Subtype.ext (congrArg (fun z : T => z.val) h)⟩
  let F := S.attach.map emb
  have hi : (G.induce T).IsIndepSet (F : Set T) := by
    intro z hz z' hz' hneq edge
    obtain ⟨u, _, hzu⟩ := mem_map.mp hz
    obtain ⟨v, _, hzv⟩ := mem_map.mp hz'
    subst z z'
    exact ind u.2 v.2 (fun equal => hneq (Subtype.ext equal)) edge
  have h := hi.card_le_indepNum
  simpa [F, typicalPackingSize] using h.trans (le_max_right 1 _)

private theorem typicalPackingSize_le_pow_card [Nonempty X] (P : Measure X) {e : ℕ}
    (G : SimpleGraph (Fin e → X)) (τ : ℝ) :
    typicalPackingSize P G τ ≤ Fintype.card X ^ e := by
  classical
  let T := supportedEmpiricalPackingTypical P e τ
  have h : (G.induce T).indepNum ≤ Fintype.card (Fin e → X) := by
    obtain ⟨S, hS⟩ := (G.induce T).exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    exact S.card_le_univ.trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
  simp only [Fintype.card_fun, Fintype.card_fin] at h
  exact max_le (Nat.one_le_pow e _ Fintype.card_pos) h

/-- Every rate strictly above typical packing capacity is an eventual log-size
bound at some fixed positive tolerance. -/
theorem exists_typicalPackingSize_bound_of_capacity_lt [Nonempty X] (P : Measure X)
    (G : (e : ℕ) → SimpleGraph (Fin e → X)) {r : ℝ} (hr : typicalPackingCapacity P G < r) :
    ∃ (C τ : ℝ), 0 ≤ C ∧ C < r ∧ 0 < τ ∧
      ∀ᶠ e : ℕ in atTop, Real.log (typicalPackingSize P (G e) τ) ≤ (e : ℝ) * C := by
  let bounds := {C : ℝ | ∃ τ : ℝ, 0 < τ ∧
    ∀ᶠ e : ℕ in atTop, Real.log (typicalPackingSize P (G e) τ) ≤ (e : ℝ) * C}
  have pos (e : ℕ) (τ : ℝ) : 0 < (typicalPackingSize P (G e) τ : ℝ) := by
    exact_mod_cast (zero_lt_one.trans_le (le_max_left 1 _))
  have nonempty : bounds.Nonempty := by
    refine ⟨Real.log (Fintype.card X), 1, zero_lt_one, .of_forall fun e => ?_⟩
    calc
      _ ≤ Real.log ((Fintype.card X : ℝ) ^ e) :=
        Real.log_le_log (pos e 1) (by exact_mod_cast typicalPackingSize_le_pow_card P (G e) 1)
      _ = _ := Real.log_pow _ _
  obtain ⟨C, ⟨τ, hτ, hC⟩, hCr⟩ := exists_lt_of_csInf_lt nonempty hr
  obtain ⟨e, he, hpos⟩ := (hC.and (eventually_gt_atTop (0 : ℕ))).exists
  have lelog : 0 ≤ Real.log (typicalPackingSize P (G e) τ) :=
    Real.log_nonneg (by exact_mod_cast (le_max_left 1 ((G e).induce _).indepNum))
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_right (lelog.trans he) (by exact_mod_cast hpos)
  exact ⟨C, τ, hC0, hCr, hτ, hC⟩

end
end SublogLookahead.InformationTheory.GraphEntropy
