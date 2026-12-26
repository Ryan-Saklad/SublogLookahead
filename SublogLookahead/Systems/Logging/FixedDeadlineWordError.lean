module

public import SublogLookahead.Systems.Logging.DeadlineConfusability
public import SublogLookahead.Systems.Logging.ReplayChunkIndex
public import SublogLookahead.InformationTheory.SourceCoding.SideInfoFixedLength

@[expose] public section

/-! The conditional error penalty of a deadline conflict after a common source prefix. -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Finset
open Foundations.Probability
open InformationTheory.SourceCoding (mass_atoms_eq)
open scoped ProbabilityTheory

variable {X Y M : Type*} [Fintype X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  {K : X → Y → ℝ} {n d : ℕ}

/-- Probability of at least one erroneous coordinate, conditional on the source word. -/
noncomputable def finiteDeadlineWordError [MeasurableSpace X] [MeasurableSingletonClass X]
    (hK : IsRowStochastic K) (dec : FiniteSideInformationDecoder n d M X Y)
    (m : M) (s : Fin n → X) : ℝ :=
  (Measure.pi (fun j => hK.toKernel (s j))).real
    {y | ¬ ∀ i, dec m i (fun j _ => y j) = s i}

omit [MeasurableSingletonClass Y] in
theorem finiteDeadlineWordError_nonneg [MeasurableSpace X] [MeasurableSingletonClass X]
    (hK : IsRowStochastic K) (dec : FiniteSideInformationDecoder n d M X Y)
    (m : M) (s : Fin n → X) : 0 ≤ finiteDeadlineWordError hK dec m s :=
  measureReal_nonneg

variable [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The whole-block error equals the mean of the word-conditional errors. -/
theorem finiteDeadlineWordError_mean (P : Measure X) [IsProbabilityMeasure P]
    (hK : IsRowStochastic K) (enc : (Fin n → X) → M)
    (dec : FiniteSideInformationDecoder n d M X Y) :
    1 - finiteSideInformationBlockSuccess P hK enc dec =
      ∑ s : Fin n → X, (Foundations.Sequence.tapeLaw P n).real {s} *
        finiteDeadlineWordError hK dec (enc s) s := by
  classical
  let μ := Foundations.Sequence.tapeLaw (P ⊗ₘ hK.toKernel) n
  let ν (s : Fin n → X) := Measure.pi fun j => hK.toKernel (s j)
  let failed (s : Fin n → X) (y : Fin n → Y) :=
    ¬ ∀ i, dec (enc s) i (fun j _ => y j) = s i
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => Y)
  have atom (v : (Fin n → X) × (Fin n → Y)) :
      μ.real {e.symm v} = (Foundations.Sequence.tapeLaw P n).real {v.1} * (ν v.1).real {v.2} := by
    simp only [μ, ν, Foundations.Sequence.tapeLaw, measureReal_def, Measure.pi_singleton,
      ENNReal.toReal_prod, ← Finset.prod_mul_distrib, ← ENNReal.toReal_mul]
    apply Finset.prod_congr rfl
    intro j _
    have h : ((e.symm v) j) = (v.1 j, v.2 j) := rfl
    rw [h, ← Set.singleton_prod_singleton, Measure.compProd_apply_prod
      (measurableSet_singleton _) (measurableSet_singleton _), lintegral_singleton, mul_comm]
  let good : Set (Fin n → X × Y) := {w | ∀ i, dec (enc (fun j => (w j).1)) i
    (fun j _ => (w j).2) = (w i).1}
  change 1 - μ.real good = _
  rw [← probReal_univ (μ := μ), ← measureReal_compl (Set.toFinite good).measurableSet,
    ← mass_atoms_eq, eventMass_def]
  calc
    _ = ∑ v : (Fin n → X) × (Fin n → Y), if failed v.1 v.2 then
        (Foundations.Sequence.tapeLaw P n).real {v.1} * (ν v.1).real {v.2} else 0 := by
      apply Fintype.sum_equiv e
      intro w
      have h : w ∈ goodᶜ ↔ failed (e w).1 (e w).2 := Iff.rfl
      have ha := atom (e w)
      rw [e.symm_apply_apply] at ha
      simp [h, ha]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      change _ = _ * (ν s).real {y | failed s y}
      rw [← mass_atoms_eq (ν s) {y | failed s y}, eventMass_def, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : failed s y <;> simp [h]

/-- The exact error mass at a coordinate's deadline is bounded by the
conditional mass of any full side-word event containing that error. -/
theorem deadlineCoordinateError_le_event (hK : IsRowStochastic K)
    (dec : FiniteSideInformationDecoder n d M X Y) (m : M) (s : Fin n → X) (i : Fin n)
    (E : Set (Fin n → Y))
    (contains : ∀ y : Fin n → Y, dec m i (fun j _ => y j) ≠ s i → y ∈ E) :
    eventMass (fun y : DeadlineSidePrefix Y i d => ∏ j, K (s j.val) (y j))
      {y | dec m i (fun j hj => y ⟨j,hj⟩) ≠ s i} ≤
      (Measure.pi (fun j => hK.toKernel (s j))).real E := by
  classical
  let μ (j : Fin n) := hK.toKernel (s j)
  let p (j : Fin n) := j.val ≤ i.val + d
  let pref (y : Fin n → Y) : DeadlineSidePrefix Y i d := fun j => y j.val
  have hp : MeasurePreserving pref (Measure.pi μ) (Measure.pi (fun j : Subtype p => μ j.val)) :=
    measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd μ p)
  have hmass (y : DeadlineSidePrefix Y i d) :
      (Measure.pi (fun j : Subtype p => μ j.val)).real {y} = ∏ j, K (s j.val) (y j) := by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ => hK.toKernel_real_singleton _ _
  simp_rw [← hmass]
  rw [mass_atoms_eq, ← hp.map_eq,
    map_measureReal_apply hp.measurable (Set.toFinite _).measurableSet]
  exact measureReal_mono (fun y hy => contains y hy) (measure_ne_top _ _)

private theorem coordinateError_le (hK : IsRowStochastic K)
    (dec : FiniteSideInformationDecoder n d M X Y) (m : M) (s : Fin n → X) (i : Fin n) :
    eventMass (fun y : DeadlineSidePrefix Y i d => ∏ j, K (s j.val) (y j))
      {y | dec m i (fun j hj => y ⟨j,hj⟩) ≠ s i} ≤ finiteDeadlineWordError hK dec m s :=
  deadlineCoordinateError_le_event hK dec m s i _ (fun _ err good => err (good i))

/-- At a deadline in a full chunk, simultaneous accuracy on two source words with
the same past chunks rules out a conflict. The overlap cost involves only the
current chunk since all previous source coordinates agree. -/
theorem deadlineWordError_add_ge_of_chunk_conflict (hK : IsRowStochastic K)
    {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (floor : ∀ x x', (∃ y, 0 < K x y ∧ 0 < K x' y) → β ≤ massOverlap (K x) (K x'))
    (dec : FiniteSideInformationDecoder n d M X Y) (m : M) {L : ℕ}
    {s t : Fin n → X} (b : Fin (n/L))
    (past : ∀ c : Fin (n/L), c < b → replayChunk s c = replayChunk t c)
    (edge : (deadlineGraph L d K).Adj (replayChunk s b) (replayChunk t b)) :
    β^L ≤ finiteDeadlineWordError hK dec m s + finiteDeadlineWordError hK dec m t := by
  classical
  obtain ⟨i, hi, different, y, hs, ht⟩ := edge
  let pos (j : Fin L) := replayChunkIndex n L (.inl (b,j))
  let u := pos i
  let I := {j : Fin n // j.val ≤ u.val + d}
  let pastPos (j : I) := j.val.val < L * b.val
  let overlap (j : I) := massOverlap (K (s j.val)) (K (t j.val))
  have uv (j : Fin L) : (pos j).val = L * b.val + j.val := by
    change (replayChunkIndex n L (.inl (b,j))).val = _
    rw [replayChunkIndex_inl_val, Nat.add_comm]
  have hpast (j : I) (hj : pastPos j) : overlap j = 1 := by
    obtain ⟨a, ha⟩ := (replayChunkIndex n L).surjective j.val
    cases a with
    | inl z =>
        obtain ⟨c,r⟩ := z
        have hc : c < b := by
          by_contra! h
          have hmul := Nat.mul_le_mul_left L h
          have hcoord := congrArg Fin.val ha
          rw [replayChunkIndex_inl_val] at hcoord
          dsimp [pastPos] at hj
          omega
        have eq : s j.val = t j.val := by rw [← ha]; exact congrFun (past c hc) r
        simp [overlap, eq, massOverlap, (hK.row (t j.val)).sum_eq_one]
    | inr r =>
        have hmul := Nat.mul_le_mul_left L b.isLt.le
        have hcoord := congrArg Fin.val ha
        change n / L * L + r.val = j.val.val at hcoord
        rw [Nat.mul_comm (n / L) L] at hcoord
        dsimp [pastPos] at hj
        omega
  have current (j : {j : I // ¬ pastPos j}) :
      ∃ a : {a : Fin L // a.val ≤ i.val + d}, pos a.val = j.1.val := by
    have upper : j.1.val.val ≤ L * b.val + i.val + d :=
      j.1.property.trans_eq (congrArg (· + d) (uv i))
    have lower : L * b.val ≤ j.1.val.val := by simpa [pastPos] using j.property
    let r : ℕ := j.1.val.val - L * b.val
    have hr : r < L := by dsimp [r]; omega
    refine ⟨⟨⟨r,hr⟩, by dsimp [r]; omega⟩, Fin.ext ?_⟩
    rw [uv]
    dsimp [r]
    omega
  let loc (j : {j : I // ¬ pastPos j}) := (current j).choose
  have hloc (j : {j : I // ¬ pastPos j}) : pos (loc j).val = j.1.val := (current j).choose_spec
  have hcard : Fintype.card {j : I // ¬ pastPos j} ≤ L := by
    apply le_trans (Fintype.card_le_of_injective (fun j => (loc j).val) ?_) (by simp)
    intro a a' eq
    apply Subtype.ext
    apply Subtype.ext
    exact (hloc a).symm.trans ((congrArg pos eq).trans (hloc a'))
  have lo : β^L ≤ ∏ j : I, overlap j := by
    rw [← Fintype.prod_subtype_mul_prod_subtype pastPos overlap]
    have hproduct : (∏ j : Subtype pastPos, overlap j.val) = 1 :=
      Finset.prod_eq_one fun j _ => hpast j.val j.property
    rw [hproduct, one_mul]
    calc
      β^L ≤ β^Fintype.card {j : I // ¬pastPos j} := pow_le_pow_of_le_one hβ hβ₁ hcard
      _ = ∏ _j : {j : I // ¬pastPos j}, β := by simp
      _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun _ _ => hβ) (fun j _ => ?_)
        change β ≤ massOverlap (K (s j.1.val)) (K (t j.1.val))
        rw [← hloc j]
        exact floor _ _ ⟨y (loc j), hs (loc j), ht (loc j)⟩
  exact lo.trans ((deadline_productOverlap_le_sum_errors K (fun x => (hK.row x).nonneg)
      (i := u) different (fun side => dec m u (fun j hj => side ⟨j,hj⟩))).trans
    (add_le_add (coordinateError_le hK dec m s u) (coordinateError_le hK dec m t u)))

end SublogLookahead.Systems.Logging
