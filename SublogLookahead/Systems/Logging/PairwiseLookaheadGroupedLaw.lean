module

public import SublogLookahead.Systems.Logging.ReplayChunkIndex
public import SublogLookahead.Foundations.Execution.Program
public import SublogLookahead.Foundations.Sequence.NoiseTape
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

@[expose] public section

/-! The conditional product law of full side-information chunks. -/

namespace SublogLookahead.Systems.Logging

open Foundations.Execution (Prefix)
open Foundations.Sequence (tapeLaw)
open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Keep the full source word and group the side-information word into its full chunks. -/
def pairwiseLookaheadGroupedMap (n L : ℕ) (w : Fin n → X × Y) :
    (Fin n → X) × (Fin (n / L) → Fin L → Y) :=
  (fun j => (w j).1, replayChunk (fun j => (w j).2))

/-- Grouping the side-information word is measurable. -/
theorem measurable_pairwiseLookaheadGroupedMap (n L : ℕ) :
    Measurable (pairwiseLookaheadGroupedMap (X := X) (Y := Y) n L) :=
  (Measurable.of_eval fun j => measurable_fst.comp (measurable_pi_apply j)).prodMk
    (Measurable.of_eval fun b => Measurable.of_eval fun j =>
      measurable_snd.comp (measurable_pi_apply (replayChunkIndex n L (.inl (b, j)))))

/-- The projected law of the full source word and the full side-information chunks. -/
noncomputable def pairwiseLookaheadGroupedLaw (P : Measure X) (κ : Kernel X Y) (n L : ℕ) :
    Measure ((Fin n → X) × (Fin (n / L) → Fin L → Y)) :=
  (tapeLaw (P ⊗ₘ κ) n).map (pairwiseLookaheadGroupedMap n L)

/-- Given the source word, the side-information row of a full chunk is the product of
its coordinate channel rows. -/
noncomputable def pairwiseLookaheadSideRow (κ : Kernel X Y) {n L : ℕ}
    (s : Fin n → X) (b : Fin (n / L)) : Measure (Fin L → Y) :=
  Measure.pi fun j => κ (replayChunk s b j)

instance (κ : Kernel X Y) [IsMarkovKernel κ] {n L : ℕ} (s : Fin n → X)
    (b : Fin (n / L)) : IsProbabilityMeasure (pairwiseLookaheadSideRow κ s b) := by
  unfold pairwiseLookaheadSideRow
  infer_instance

section Countable

variable [Countable X] [MeasurableSingletonClass X]

/-- Given the full source word, the full side-information chunks are sampled independently
from their side-information rows. -/
noncomputable def pairwiseLookaheadSideKernel (κ : Kernel X Y) (n L : ℕ) :
    Kernel (Fin n → X) (Fin (n / L) → Fin L → Y) :=
  Kernel.ofFunOfCountable fun s => Measure.pi (pairwiseLookaheadSideRow κ s)

instance (κ : Kernel X Y) [IsMarkovKernel κ] (n L : ℕ) :
    IsMarkovKernel (pairwiseLookaheadSideKernel κ n L) :=
  ⟨fun s => by
    change IsProbabilityMeasure (Measure.pi (pairwiseLookaheadSideRow κ s))
    infer_instance⟩

omit [Countable X] in
private theorem compProd_singleton_prod (P : Measure X) [SFinite P]
    (κ : Kernel X Y) [IsSFiniteKernel κ] (x : X) (E : Set Y) (hE : MeasurableSet E) :
    (P ⊗ₘ κ) ({x} ×ˢ E) = P {x} * κ x E := by
  rw [Measure.compProd_apply_prod (measurableSet_singleton _) hE, lintegral_singleton, mul_comm]

variable [Countable Y] [MeasurableSingletonClass Y]

set_option maxHeartbeats 1000000 in
/-- The grouped tape first samples the iid source word and then samples independent
side-information chunks according to that word. -/
theorem pairwiseLookaheadGroupedLaw_eq_compProd (P : Measure X) [IsFiniteMeasure P]
    (κ : Kernel X Y) [IsMarkovKernel κ] (n L : ℕ) :
    pairwiseLookaheadGroupedLaw P κ n L = (tapeLaw P n) ⊗ₘ pairwiseLookaheadSideKernel κ n L := by
  classical
  apply Measure.ext_of_singleton
  rintro ⟨s, t⟩
  let e := replayChunkIndex n L
  let coordinateEvent : (Fin (n / L) × Fin L) ⊕ Fin (n % L) → Set (X × Y)
    | .inl (b, j) => {(s (e (.inl (b, j))), t b j)}
    | .inr j => {s (e (.inr j))} ×ˢ Set.univ
  have preimage : pairwiseLookaheadGroupedMap n L ⁻¹' {(s, t)} =
      Set.univ.pi (fun j => coordinateEvent (e.symm j)) := by
    ext w
    change ((fun j => (w j).1), replayChunk (fun j => (w j).2)) = (s, t) ↔ _
    simp only [Prod.mk.injEq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨hs, ht⟩ j
      obtain ⟨k, rfl⟩ := e.surjective j
      rw [e.symm_apply_apply]
      cases k with
      | inl k =>
          rcases k with ⟨b, a⟩
          change w (e (.inl (b, a))) = (s (e (.inl (b, a))), t b a)
          exact Prod.ext (congrFun hs _) (congrFun (congrFun ht b) a)
      | inr a => exact ⟨congrFun hs _, Set.mem_univ _⟩
    · intro hw
      have hw' (k) : w (e k) ∈ coordinateEvent k := by simpa only [e.symm_apply_apply] using hw (e k)
      constructor
      · funext j
        obtain ⟨k, rfl⟩ := e.surjective j
        cases k with
        | inl k =>
            rcases k with ⟨b, a⟩
            exact congrArg Prod.fst (Set.mem_singleton_iff.mp (hw' (.inl (b, a))))
        | inr a => exact Set.mem_singleton_iff.mp (hw' (.inr a)).1
      · funext b a
        exact congrArg Prod.snd (Set.mem_singleton_iff.mp (hw' (.inl (b, a))))
  unfold pairwiseLookaheadGroupedLaw
  rw [Measure.map_apply (measurable_pairwiseLookaheadGroupedMap n L) (measurableSet_singleton _), preimage,
    show ({(s, t)} : Set _) = {s} ×ˢ {t} from Set.singleton_prod_singleton.symm,
    compProd_singleton_prod _ _ _ _ (measurableSet_singleton _)]
  change (Measure.pi (fun _ : Fin n => P ⊗ₘ κ))
      (Set.univ.pi (fun j => coordinateEvent (e.symm j))) =
    (Measure.pi (fun _ : Fin n => P)) {s} * (Measure.pi (pairwiseLookaheadSideRow κ s)) {t}
  rw [Measure.pi_pi, Measure.pi_singleton, Measure.pi_singleton]
  have joint_prod : (∏ j, (P ⊗ₘ κ) (coordinateEvent (e.symm j))) =
      ∏ k, (P ⊗ₘ κ) (coordinateEvent k) :=
    (Fintype.prod_equiv e _ _ (fun k => by rw [e.symm_apply_apply])).symm
  have source_prod : (∏ j, P {s j}) = ∏ k, P {s (e k)} :=
    (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
  rw [joint_prod, source_prod]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  have full (b : Fin (n / L) × Fin L) : (P ⊗ₘ κ) (coordinateEvent (.inl b)) =
      P {s (e (.inl b))} * κ (s (e (.inl b))) {t b.1 b.2} := by
    change (P ⊗ₘ κ) {(s (e (.inl b)), t b.1 b.2)} = _
    rw [← Set.singleton_prod_singleton, compProd_singleton_prod _ _ _ _ (measurableSet_singleton _)]
  have tail (j : Fin (n % L)) : (P ⊗ₘ κ) (coordinateEvent (.inr j)) = P {s (e (.inr j))} := by
    change (P ⊗ₘ κ) ({s (e (.inr j))} ×ˢ Set.univ) = _
    rw [compProd_singleton_prod _ _ _ _ MeasurableSet.univ, measure_univ, mul_one]
  simp_rw [full, tail, Finset.prod_mul_distrib, Fintype.prod_prod_type,
    pairwiseLookaheadSideRow, Measure.pi_singleton]
  simp only [replayChunk, e, mul_right_comm]

/-- Discarding the grouped side-information tape leaves the iid source law. -/
theorem pairwiseLookaheadGroupedLaw_source (P : Measure X) [IsFiniteMeasure P]
    (κ : Kernel X Y) [IsMarkovKernel κ] (n L : ℕ) :
    (pairwiseLookaheadGroupedLaw P κ n L).fst = tapeLaw P n := by
  rw [pairwiseLookaheadGroupedLaw_eq_compProd, Measure.fst_compProd]

/-- A source atom and a grouped side-information event factor into the source mass
and the probability of that event under the conditional product law. -/
theorem pairwiseLookaheadGroupedLaw_fiber (P : Measure X) [IsFiniteMeasure P]
    (κ : Kernel X Y) [IsMarkovKernel κ] {n L : ℕ} (s : Fin n → X)
    (E : Set (Fin (n / L) → Fin L → Y)) :
    pairwiseLookaheadGroupedLaw P κ n L ({s} ×ˢ E) =
      (tapeLaw P n) {s} * (Measure.pi (pairwiseLookaheadSideRow κ s)) E := by
  rw [pairwiseLookaheadGroupedLaw_eq_compProd]
  exact compProd_singleton_prod (tapeLaw P n) (pairwiseLookaheadSideKernel κ n L) s E
    (Set.to_countable E).measurableSet

/-- Real-valued form of the joint mass of a source atom and a grouped side-information event. -/
theorem pairwiseLookaheadGroupedLaw_fiber_real (P : Measure X) [IsFiniteMeasure P]
    (κ : Kernel X Y) [IsMarkovKernel κ] {n L : ℕ} (s : Fin n → X)
    (E : Set (Fin (n / L) → Fin L → Y)) :
    (pairwiseLookaheadGroupedLaw P κ n L).real ({s} ×ˢ E) =
      (tapeLaw P n).real {s} * (Measure.pi (pairwiseLookaheadSideRow κ s)).real E := by
  simp only [measureReal_def, pairwiseLookaheadGroupedLaw_fiber, ENNReal.toReal_mul]

end Countable

/-- Given a source word, an observed side-information prefix and an event at the next
chunk have the product of the singleton row masses and the current event mass. -/
theorem pairwiseLookaheadSide_past_current (κ : Kernel X Y) [IsMarkovKernel κ]
    {n L : ℕ} (s : Fin n → X) (i : Fin (n / L))
    (u : Prefix (fun _ => Fin L → Y) i) (E : Set (Fin L → Y)) :
    (Measure.pi (pairwiseLookaheadSideRow κ s))
        {t | (∀ b (h : b < i), t b = u b h) ∧ t i ∈ E} =
      (∏ b : {b // b < i}, (pairwiseLookaheadSideRow κ s b.1) {u b.1 b.2}) *
        (pairwiseLookaheadSideRow κ s i) E := by
  classical
  let earlier := Finset.univ.filter (fun b => b < i)
  let events (b) : Set (Fin L → Y) := if h : b < i then {u b h} else E
  have event_eq : {t | (∀ b (h : b < i), t b = u b h) ∧ t i ∈ E} =
      ((insert i earlier : Finset _) : Set _).pi events := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_insert, earlier,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hp, he⟩ b (rfl | hb)
      · simpa [events] using he
      · simpa [events, hb] using hp b hb
    · intro h
      refine ⟨fun b hb => ?_, ?_⟩
      · simpa [events, hb] using h b (Or.inr hb)
      · simpa [events] using h i (Or.inl rfl)
  have hi : i ∉ earlier := by simp [earlier]
  rw [event_eq, Measure.pi_pi_finset, Finset.prod_insert hi, mul_comm]
  congr 1
  · change (∏ b ∈ Finset.univ.filter (fun b => b < i), (pairwiseLookaheadSideRow κ s b) (events b)) = _
    rw [← Finset.prod_subtype_eq_prod_filter, Finset.subtype_univ]
    apply Finset.prod_congr rfl
    intro b _
    simp [events, b.2]
  · simp [events]

/-- Real-valued conditional factorization for a side-information prefix and a current event. -/
theorem pairwiseLookaheadSide_past_current_real (κ : Kernel X Y) [IsMarkovKernel κ]
    {n L : ℕ} (s : Fin n → X) (i : Fin (n / L))
    (u : Prefix (fun _ => Fin L → Y) i) (E : Set (Fin L → Y)) :
    (Measure.pi (pairwiseLookaheadSideRow κ s)).real
        {t | (∀ b (h : b < i), t b = u b h) ∧ t i ∈ E} =
      (∏ b : {b // b < i}, (pairwiseLookaheadSideRow κ s b.1).real {u b.1 b.2}) *
        (pairwiseLookaheadSideRow κ s i).real E := by
  simp only [measureReal_def, pairwiseLookaheadSide_past_current, ENNReal.toReal_mul,
    ENNReal.toReal_prod]

end SublogLookahead.Systems.Logging
