module

public import SublogLookahead.Systems.Logging.FiniteSourceLookaheadLaw
public import SublogLookahead.Systems.Logging.ChunkColorRecovery
public import SublogLookahead.Systems.Logging.DeadlineConfusability

@[expose] public section

/-! Lift a covering code on complete source chunks to the actual side-information deadlines. -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Foundations.Probability
open Foundations.Sequence (tapeLaw)
open scoped ProbabilityTheory

/-- An independent-set template for the complete chunks gives an admissible
deadline decoder after adding the late letters and the remainder to the message.
Every uncovered source tape is counted as an error. -/
theorem exists_deadline_code_of_chunk_cover {X Y J M : Type*}
    [Fintype X] [Fintype Y] [Nonempty M] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure X) [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K)
    {n k d : ℕ} (hdk : d ≤ k)
    (S : J → Set (Fin k → X)) (independent : ∀ j, (deadlineGraph k d K).IsIndepSet (S j))
    (book : M → Fin (n / k) → J) :
    ∃ enc : (Fin n → X) → DeadlineCoverMessage X n k d M,
      ∃ dec : FiniteSideInformationDecoder n d (DeadlineCoverMessage X n k d M) X Y,
        1 - finiteSideInformationBlockSuccess P hK enc dec ≤
          (tapeLaw (tapeLaw P k) (n / k)).real {u | ¬ ∃ m, ∀ b, u b ∈ S (book m b)} := by
  classical
  have : Nonempty X := nonempty_of_isProbabilityMeasure P
  choose recover correct using fun j => (deadlineGraph_isIndepSet_iff K (S j)).1 (independent j)
  let e := replayChunkIndex n k
  let late (j : Fin d) : Fin k := ⟨k - d + j.val, by have := j.isLt; omega⟩
  let covered (s : Fin n → X) := ∃ m, ∀ b, replayChunk s b ∈ S (book m b)
  let select (s : Fin n → X) : M := if h : covered s then h.choose else Classical.choice inferInstance
  have select_correct (s : Fin n → X) (hs : covered s) :
      ∀ b, replayChunk s b ∈ S (book (select s) b) := by
    simpa only [select, dite_eq_left hs] using hs.choose_spec
  let enc (s : Fin n → X) : DeadlineCoverMessage X n k d M :=
    (select s, fun b j => replayChunk s b (late j), fun j => s (e (.inr j)))
  let dec : FiniteSideInformationDecoder n d (DeadlineCoverMessage X n k d M) X Y :=
    fun msg i read =>
      match e.symm i with
      | .inr j => msg.2.2 j
      | .inl (b,j) =>
        if hj : j.val + d < k then
          recover (book msg.1 b) j (fun t =>
            let atIndex := e (.inl (b,t.val))
            if h : atIndex.val ≤ i.val + d then read atIndex h else read i (Nat.le_add_right _ _))
        else
          msg.2.1 b ⟨j.val - (k-d), by have := j.isLt; omega⟩
  have exactOn (s : Fin n → X) (y : Fin n → Y) (has : covered s)
      (positive : ∀ j, 0 < K (s j) (y j)) (i : Fin n) :
      dec (enc s) i (fun j _ => y j) = s i := by
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inr j => simp [dec, enc]
    | inl j =>
      obtain ⟨b,t⟩ := j
      simp only [dec, Equiv.symm_apply_apply, enc]
      split_ifs with h
      · have within (a : {a : Fin k // a.val ≤ t.val + d}) :
            (e (.inl (b,a.val))).val ≤ (e (.inl (b,t))).val + d := by
          change (replayChunkIndex n k (.inl (b,a.val))).val ≤
            (replayChunkIndex n k (.inl (b,t))).val + d
          rw [replayChunkIndex_inl_val, replayChunkIndex_inl_val]
          have := a.property
          omega
        simp only [within, dite_eq_left]
        exact correct (book (select s) b) (replayChunk s b) (select_correct s has b)
          t h (fun a => y (e (.inl (b,a.val)))) (fun a => positive _)
      · have he : late ⟨t.val - (k-d), by have := t.isLt; omega⟩ = t := by
          apply Fin.ext
          dsimp [late]
          omega
        rw [he]
        rfl
  refine ⟨enc, dec, ?_⟩
  let μ := tapeLaw (P ⊗ₘ hK.toKernel) n
  let good : Set (Fin n → X × Y) :=
    {w | ∀ i, dec (enc (fun j => (w j).1)) i (fun j _ => (w j).2) = (w i).1}
  let fail : Set (Fin (n/k) → Fin k → X) := {u | ¬ ∃ m, ∀ b, u b ∈ S (book m b)}
  let crop (w : Fin n → X × Y) := replayChunk (k := k) (fun j => (w j).1)
  have chunks : MeasurePreserving (fun (s : Fin n → X) => replayChunk (k := k) s)
      (tapeLaw P n) (tapeLaw (tapeLaw P k) (n/k)) :=
    ⟨measurable_of_finite _, map_replayChunks P n k⟩
  have crop_law : MeasurePreserving crop μ (tapeLaw (tapeLaw P k) (n/k)) :=
    chunks.comp (tapeLaw_compProd_measurePreserving_source P hK.toKernel n)
  change 1 - μ.real good ≤ (tapeLaw (tapeLaw P k) (n/k)).real fail
  rw [← crop_law.map_eq, map_measureReal_apply crop_law.measurable (Set.toFinite fail).measurableSet,
    ← probReal_univ (μ := μ), ← measureReal_compl (Set.toFinite good).measurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [tapeLaw_compProd_ae_positive P hK n] with w hw hbad hcovered
  apply hbad
  intro i
  exact exactOn (fun j => (w j).1) (fun j => (w j).2) hcovered (fun j => (hw j).2) i

end SublogLookahead.Systems.Logging
