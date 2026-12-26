module

public import SublogLookahead.Systems.Logging.PairwiseLookaheadGroupedLaw
public import SublogLookahead.InformationTheory.SourceCoding.SideInfoFixedLength

@[expose] public section

/-! Reference rows for the grouped product law after an arbitrary source-only message. -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory ProbabilityTheory
open Foundations.Execution (Prefix restrict)
open Foundations.Probability (IsProbVec eventMass eventMass_def)
open Foundations.Sequence (tapeLaw)
open InformationTheory.SourceCoding (mass_atoms_eq)
open scoped ProbabilityTheory

variable {X Y : Type*} [Fintype X] [Fintype Y]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  {n L : ℕ}

private theorem groupedLaw_sum_source (P : Measure X) [IsFiniteMeasure P]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (A : Set ((Fin n → X) × (Fin (n / L) → Fin L → Y))) :
    (pairwiseLookaheadGroupedLaw P κ n L).real A =
      ∑ s : Fin n → X, (tapeLaw P n).real {s} *
        (Measure.pi (pairwiseLookaheadSideRow κ s)).real (Prod.mk s ⁻¹' A) := by
  classical
  rw [measureReal_def, pairwiseLookaheadGroupedLaw_eq_compProd,
    Measure.compProd_apply (Set.toFinite A).measurableSet, lintegral_fintype,
    ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro s _
    change ((Measure.pi (pairwiseLookaheadSideRow κ s)) (Prod.mk s ⁻¹' A) *
      (tapeLaw P n) {s}).toReal = _
    simp only [ENNReal.toReal_mul, measureReal_def, mul_comm]
  · intro s _
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

/-- Fix an arbitrary source event that identifies the past source chunks. For any
test of the current side chunk, the past-side likelihood factors out of the source sum.
The source event may restrict the output of an encoder on the entire source word. -/
theorem groupedLaw_past_current_factor (P : Measure X) [IsFiniteMeasure P]
    (κ : Kernel X Y) [IsMarkovKernel κ] (b : Fin (n / L))
    (pastX : Prefix (fun _ => Fin L → X) b) (pastY : Prefix (fun _ => Fin L → Y) b)
    (A : Set (Fin n → X)) (hA : ∀ s ∈ A, restrict (replayChunk s) b = pastX)
    (test : (Fin n → X) → Set (Fin L → Y)) :
    (pairwiseLookaheadGroupedLaw P κ n L).real
      {u | u.1 ∈ A ∧ restrict u.2 b = pastY ∧ u.2 b ∈ test u.1} =
      (∏ a : {a : Fin (n / L) // a < b},
        (Measure.pi (fun j => κ (pastX a.1 a.2 j))).real {pastY a.1 a.2}) *
      eventMass (fun s => (tapeLaw P n).real {s} *
        (pairwiseLookaheadSideRow κ s b).real (test s)) A := by
  classical
  rw [groupedLaw_sum_source, eventMass_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ A
  · have section_eq : Prod.mk s ⁻¹' {u : (Fin n → X) × (Fin (n / L) → Fin L → Y) |
          u.1 ∈ A ∧ restrict u.2 b = pastY ∧ u.2 b ∈ test u.1} =
        {t | (∀ a (ha : a < b), t a = pastY a ha) ∧ t b ∈ test s} := by
      ext t
      change (s ∈ A ∧ restrict t b = pastY ∧ t b ∈ test s) ↔ _
      simp only [hs, true_and, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h, he⟩
        exact ⟨fun a ha => congrFun (congrFun h a) ha, he⟩
      · rintro ⟨h, he⟩
        exact ⟨funext fun a => funext (h a), he⟩
    rw [section_eq, pairwiseLookaheadSide_past_current_real, ite_eq_left hs]
    have past_eq (a : {a : Fin (n / L) // a < b}) :
        replayChunk s a.1 = pastX a.1 a.2 :=
      congrFun (congrFun (hA s hs) a.1) a.2
    simp only [pairwiseLookaheadSideRow, past_eq]
    ring
  · simp [hs]

/-- The likelihood of an observed side history is constant on every source event
that fixes its true source history. -/
theorem groupedLaw_past_factor (P : Measure X) [IsFiniteMeasure P]
    (κ : Kernel X Y) [IsMarkovKernel κ] (b : Fin (n / L))
    (pastX : Prefix (fun _ => Fin L → X) b) (pastY : Prefix (fun _ => Fin L → Y) b)
    (A : Set (Fin n → X)) (hA : ∀ s ∈ A, restrict (replayChunk s) b = pastX) :
    (pairwiseLookaheadGroupedLaw P κ n L).real {u | u.1 ∈ A ∧ restrict u.2 b = pastY} =
      (∏ a : {a : Fin (n / L) // a < b},
        (Measure.pi (fun j => κ (pastX a.1 a.2 j))).real {pastY a.1 a.2}) *
      (tapeLaw P n).real A := by
  simpa [mass_atoms_eq] using
    groupedLaw_past_current_factor P κ b pastX pastY A hA (fun _ => Set.univ)

/-- Within a source-history fiber, the reference law of the next source chunk
ignores the observed side history. The identity includes null fibers. -/
theorem groupedLaw_source_row (P : Measure X) [IsFiniteMeasure P]
    (κ : Kernel X Y) [IsMarkovKernel κ] (b : Fin (n / L))
    (pastX : Prefix (fun _ => Fin L → X) b) (pastY : Prefix (fun _ => Fin L → Y) b)
    (A : Set (Fin n → X)) (hA : ∀ s ∈ A, restrict (replayChunk s) b = pastX)
    (E : Set (Fin L → X)) :
    (pairwiseLookaheadGroupedLaw P κ n L).real
        {u | (u.1 ∈ A ∧ replayChunk u.1 b ∈ E) ∧ restrict u.2 b = pastY} *
      (tapeLaw P n).real A =
      (pairwiseLookaheadGroupedLaw P κ n L).real {u | u.1 ∈ A ∧ restrict u.2 b = pastY} *
        (tapeLaw P n).real {s | s ∈ A ∧ replayChunk s b ∈ E} := by
  have current := groupedLaw_past_factor P κ b pastX pastY
    {s | s ∈ A ∧ replayChunk s b ∈ E} (fun s hs => hA s hs.1)
  simp only [Set.mem_ofPred_eq] at current
  rw [current, groupedLaw_past_factor P κ b pastX pastY A hA]
  ring

/-- On a positive source-history fiber, the source conditional row is the source-only
ratio, whether or not the side history is known. -/
theorem groupedLaw_source_row_normalized (P : Measure X) [IsFiniteMeasure P]
    (κ : Kernel X Y) [IsMarkovKernel κ] (b : Fin (n / L))
    (pastX : Prefix (fun _ => Fin L → X) b) (pastY : Prefix (fun _ => Fin L → Y) b)
    (A : Set (Fin n → X)) (hA : ∀ s ∈ A, restrict (replayChunk s) b = pastX)
    (hmass : 0 < (tapeLaw P n).real A) (E : Set (Fin L → X)) :
    (pairwiseLookaheadGroupedLaw P κ n L).real
      {u | (u.1 ∈ A ∧ replayChunk u.1 b ∈ E) ∧ restrict u.2 b = pastY} =
      (pairwiseLookaheadGroupedLaw P κ n L).real {u | u.1 ∈ A ∧ restrict u.2 b = pastY} *
        ((tapeLaw P n).real {s | s ∈ A ∧ replayChunk s b ∈ E} / (tapeLaw P n).real A) := by
  rw [← mul_div_assoc]
  exact (eq_div_iff hmass.ne').2 (groupedLaw_source_row P κ b pastX pastY A hA E)

/-- The next-source row is stochastic and can be chosen from the source-only
fiber. Its choice on a null source fiber has no effect on the joint law. -/
theorem exists_groupedLaw_source_row (P : Measure X) [IsProbabilityMeasure P]
    (κ : Kernel X Y) [IsMarkovKernel κ] (b : Fin (n / L))
    (pastX : Prefix (fun _ => Fin L → X) b)
    (A : Set (Fin n → X)) (hA : ∀ s ∈ A, restrict (replayChunk s) b = pastX) :
    ∃ row : (Fin L → X) → ℝ, IsProbVec row ∧
      ∀ (pastY : Prefix (fun _ => Fin L → Y) b) (x : Fin L → X),
        (pairwiseLookaheadGroupedLaw P κ n L).real
            {u | (u.1 ∈ A ∧ replayChunk u.1 b = x) ∧ restrict u.2 b = pastY} =
          (pairwiseLookaheadGroupedLaw P κ n L).real {u | u.1 ∈ A ∧ restrict u.2 b = pastY} *
            row x := by
  classical
  let src := tapeLaw P n
  by_cases h : 0 < src.real A
  · let sub (x : Fin L → X) := {s | s ∈ A ∧ replayChunk s b = x}
    have partition : (∑ x, src.real (sub x)) = src.real A := by
      calc
        _ = ∑ x : Fin L → X, ∑ s : Fin n → X,
            if s ∈ A ∧ replayChunk s b = x then src.real {s} else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          rw [← mass_atoms_eq src (sub x), eventMass_def]
          simp only [sub, Set.mem_ofPred_eq]
        _ = ∑ s : Fin n → X, if s ∈ A then src.real {s} else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro s _
          by_cases hs : s ∈ A
          · simp [hs, eq_comm]
          · simp [hs]
        _ = _ := by rw [← mass_atoms_eq src A, eventMass_def]
    refine ⟨fun x => src.real (sub x) / src.real A, ⟨fun _ => div_nonneg measureReal_nonneg h.le,
      ?_⟩, ?_⟩
    · rw [← Finset.sum_div, partition, div_self h.ne']
    · intro pastY x
      simpa only [Set.mem_singleton_iff] using
        groupedLaw_source_row_normalized P κ b pastX pastY A hA h ({x} : Set (Fin L → X))
  · have zero : src.real A = 0 := le_antisymm (le_of_not_gt h) measureReal_nonneg
    have : Nonempty X := nonempty_of_isProbabilityMeasure P
    let x₀ : Fin L → X := fun _ => Classical.choice inferInstance
    refine ⟨fun x => if x = x₀ then 1 else 0, ⟨?_, by simp⟩, ?_⟩
    · intro x
      by_cases hx : x = x₀ <;> simp [hx]
    intro pastY x
    have subset_zero : src.real {s | s ∈ A ∧ replayChunk s b = x} = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      have inside : {s : Fin n → X | s ∈ A ∧ replayChunk s b = x} ⊆ A :=
        fun _ hs => hs.1
      exact (measureReal_mono inside).trans_eq zero
    have current := groupedLaw_past_factor P κ b pastX pastY
      {s | s ∈ A ∧ replayChunk s b = x} (fun s hs => hA s hs.1)
    simp only [Set.mem_ofPred_eq] at current
    rw [current, groupedLaw_past_factor P κ b pastX pastY A hA]
    change _ * src.real {s | s ∈ A ∧ replayChunk s b = x} =
      _ * src.real A * (if x = x₀ then 1 else 0)
    rw [subset_zero, zero]
    simp

/-- After the current source chunk is fixed, the conditional side row is the
product channel for that chunk. The equality includes null histories. -/
theorem groupedLaw_side_row (P : Measure X) [IsFiniteMeasure P]
    (κ : Kernel X Y) [IsMarkovKernel κ] (b : Fin (n / L))
    (pastX : Prefix (fun _ => Fin L → X) b) (pastY : Prefix (fun _ => Fin L → Y) b)
    (A : Set (Fin n → X)) (hA : ∀ s ∈ A, restrict (replayChunk s) b = pastX)
    (x : Fin L → X) (hx : ∀ s ∈ A, replayChunk s b = x) (E : Set (Fin L → Y)) :
    (pairwiseLookaheadGroupedLaw P κ n L).real
        {u | u.1 ∈ A ∧ restrict u.2 b = pastY ∧ u.2 b ∈ E} =
      (pairwiseLookaheadGroupedLaw P κ n L).real {u | u.1 ∈ A ∧ restrict u.2 b = pastY} *
        (Measure.pi (fun j => κ (x j))).real E := by
  classical
  rw [groupedLaw_past_current_factor P κ b pastX pastY A hA (fun _ => E),
    groupedLaw_past_factor P κ b pastX pastY A hA, mul_assoc]
  congr 1
  rw [← mass_atoms_eq (tapeLaw P n) A, eventMass_def, eventMass_def, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s ∈ A
  · simp only [hs, ite_true, pairwiseLookaheadSideRow, hx s hs]
  · simp [hs]

end SublogLookahead.Systems.Logging
