module

public import SublogLookahead.Systems.Logging.ReplayChunkIndex
public import SublogLookahead.Systems.Logging.FiniteSideInformationStatement

@[expose] public section

/-! # Fixed-window source recovery from a proper channel coloring -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Foundations.Probability
open Foundations.Sequence (tapeLaw)
open scoped Classical

variable {X Y C M : Type*} [MeasurableSpace X]

/-- Decode a supported source block within its color class using its full side word. -/
noncomputable def channelBlockColorDecode [Nonempty X] {P : Measure X} {K : X → Y → ℝ} {k : ℕ}
    (color : (finiteChannelBlockConfusability P K k).Coloring C)
    (c : C) (y : Fin k → Y) : Fin k → X :=
  if h : ∃ s : Fin k → X, color s = c ∧ (∀ j, 0 < P.real {s j}) ∧ (∀ j, 0 < K (s j) (y j))
  then h.choose else fun _ => Classical.choice inferInstance

/-- A proper color and a possible side word recover the source block exactly. -/
theorem channelBlockColorDecode_eq [Nonempty X] {P : Measure X} {K : X → Y → ℝ} {k : ℕ}
    (color : (finiteChannelBlockConfusability P K k).Coloring C)
    (s : Fin k → X) (y : Fin k → Y) (hP : ∀ j, 0 < P.real {s j})
    (hK : ∀ j, 0 < K (s j) (y j)) :
    channelBlockColorDecode color (color s) y = s := by
  unfold channelBlockColorDecode
  let witness : ∃ t : Fin k → X, color t = color s ∧
      (∀ j, 0 < P.real {t j}) ∧ (∀ j, 0 < K (t j) (y j)) := ⟨s, rfl, hP, hK⟩
  rw [dite_eq_left witness]
  by_contra h
  obtain ⟨he, hpos, hrow⟩ := witness.choose_spec
  exact color.valid ⟨h, hpos, hP, fun j => ⟨y j, hrow j, hK j⟩⟩ he

/-- Every position of a full chunk can see the entire chunk at lookahead \(k-1\). -/
theorem replayChunkIndex_within_pred {n k : ℕ} (b : Fin (n/k)) (i j : Fin k) :
    (replayChunkIndex n k (.inl (b, j))).val ≤
      (replayChunkIndex n k (.inl (b, i))).val + (k - 1) := by
  rw [replayChunkIndex_inl_val, replayChunkIndex_inl_val]
  omega

/-- Encode the full chunk colors and send the last incomplete chunk directly. -/
def encodeChunkColors {P : Measure X} {K : X → Y → ℝ} {n k : ℕ}
    (color : (finiteChannelBlockConfusability P K k).Coloring C)
    (encode : (Fin (n/k) → C) → M) (x : Fin n → X) : M × (Fin (n%k) → X) :=
  (encode (fun b => color (replayChunk x b)), fun j => x (replayChunkIndex n k (.inr j)))

/-- Recover all color labels from the message, then use only the side symbols of
the relevant full chunk. -/
noncomputable def decodeChunkColors [Nonempty X] {P : Measure X} {K : X → Y → ℝ} {n k : ℕ}
    (color : (finiteChannelBlockConfusability P K k).Coloring C)
    (decode : M → Fin (n/k) → C) :
    FiniteSideInformationDecoder n (k-1) (M × (Fin (n%k) → X)) X Y :=
  fun msg i read =>
    match (replayChunkIndex n k).symm i with
    | .inr j => msg.2 j
    | .inl (b,j) => channelBlockColorDecode color (decode msg.1 b) (fun t =>
        let idx := replayChunkIndex n k (.inl (b,t))
        if h : idx.val ≤ i.val + (k-1) then read idx h else read i (Nat.le_add_right _ _)) j

/-- Correct color labels imply correct source recovery at every deadline on
supported source-side tapes. -/
theorem decodeChunkColors_eq [Nonempty X] {P : Measure X} {K : X → Y → ℝ} {n k : ℕ}
    (color : (finiteChannelBlockConfusability P K k).Coloring C)
    (encode : (Fin (n/k) → C) → M) (decode : M → Fin (n/k) → C)
    (x : Fin n → X) (y : Fin n → Y)
    (hP : ∀ j, 0 < P.real {x j}) (hK : ∀ j, 0 < K (x j) (y j))
    (good : decode (encode (fun b => color (replayChunk x b))) = fun b => color (replayChunk x b))
    (i : Fin n) :
    decodeChunkColors color decode (encodeChunkColors color encode x) i (fun j _ => y j) = x i := by
  obtain ⟨j, rfl⟩ := (replayChunkIndex n k).surjective i
  cases j with
  | inl idx =>
      rcases idx with ⟨b,t⟩
      simp only [decodeChunkColors, Equiv.symm_apply_apply, encodeChunkColors,
        replayChunkIndex_within_pred, dite_eq_left]
      rw [congrFun good b]
      exact congrFun (channelBlockColorDecode_eq color (replayChunk x b) (replayChunk y b)
        (fun j => hP _) (fun j => hK _)) t
  | inr j =>
      simp [decodeChunkColors, encodeChunkColors]

variable [MeasurableSingletonClass X]

/-- Disjoint complete chunks of an iid tape are independent copies of the chunk law. -/
theorem map_replayChunks (P : Measure X) [IsProbabilityMeasure P] [Countable X] (n k : ℕ) :
    (tapeLaw P n).map (fun x => replayChunk (k := k) x) = tapeLaw (tapeLaw P k) (n/k) := by
  classical
  apply Measure.ext_of_singleton
  intro t
  let e := replayChunkIndex n k
  let event : (Fin (n/k) × Fin k) ⊕ Fin (n%k) → Set X
    | .inl (b,j) => {t b j}
    | .inr _ => Set.univ
  have box : (fun x : Fin n → X => replayChunk (k := k) x) ⁻¹' {t} =
      Set.univ.pi (fun j => event (e.symm j)) := by
    ext x
    change replayChunk (k := k) x = t ↔ x ∈ Set.univ.pi (fun j => event (e.symm j))
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hx j
      obtain ⟨j, rfl⟩ := e.surjective j
      rw [e.symm_apply_apply]
      cases j with
      | inl z => exact congrFun (congrFun hx z.1) z.2
      | inr z => exact Set.mem_univ _
    · intro hx
      funext b j
      have hj := hx (e (.inl (b,j)))
      simpa only [Equiv.symm_apply_apply, event, Set.mem_singleton_iff, replayChunk, e] using hj
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), box,
    tapeLaw, Measure.pi_pi, tapeLaw, Measure.pi_singleton]
  have reindex : (∏ j, P (event (e.symm j))) = ∏ i, P (event i) :=
    (Fintype.prod_equiv e _ _ (fun i => by rw [e.symm_apply_apply])).symm
  rw [reindex, Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp [event, tapeLaw, Measure.pi_singleton]

end SublogLookahead.Systems.Logging
