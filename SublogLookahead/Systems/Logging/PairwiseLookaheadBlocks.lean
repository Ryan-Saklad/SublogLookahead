module

public import SublogLookahead.Systems.Logging.ReplayChunkIndex
public import SublogLookahead.Systems.Logging.FiniteSideInformationStatement
public import SublogLookahead.Foundations.Execution.Program

@[expose] public section

/-! Grouping fixed-deadline decoding into early targets and complete side blocks. -/

namespace SublogLookahead.Systems.Logging

open Foundations.Execution (Prefix restrict)

variable {n early d : ℕ} {X Y M : Type*}

/-- Divide a tape into full chunks and a remainder, with an early target and a
late suffix in each full chunk. -/
def replayChunkSplit (n early d : ℕ) (X : Type*) :
    (Fin n → X) ≃ ((Fin (n / (early + d)) → (Fin early → X) × (Fin d → X)) ×
      (Fin (n % (early + d)) → X)) :=
  (Equiv.arrowCongr (replayChunkIndex n (early + d)).symm (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ X).trans
      (Equiv.prodCongr ((Equiv.curry _ _ X).trans
        (Equiv.piCongrRight fun _ =>
          (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
            (Equiv.sumArrowEquivProdArrow _ _ X))) (Equiv.refl _)))

/-- The early coordinates are the first positions of each consecutive full block. -/
theorem replayChunkSplit_early (x : Fin n → X) (b : Fin (n / (early + d))) (j : Fin early) :
    ((replayChunkSplit n early d X x).1 b).1 j =
      replayChunk x b (Fin.castAdd d j) := rfl

/-- The late coordinates are the last positions of each consecutive full block. -/
theorem replayChunkSplit_late (x : Fin n → X) (b : Fin (n / (early + d))) (j : Fin d) :
    ((replayChunkSplit n early d X x).1 b).2 j =
      replayChunk x b (Fin.natAdd early j) := rfl

/-- A coordinate through an early target's deadline must belong to the current
full block or an earlier one. -/
theorem replayEarly_deadline {b : Fin (n / (early + d))} {i : Fin early} {j : Fin n}
    (deadline : j.val ≤ (replayChunkIndex n (early + d) (.inl (b, Fin.castAdd d i))).val + d) :
    ∃ (c : Fin (n / (early + d))) (t : Fin (early + d)),
      c ≤ b ∧ j = replayChunkIndex n (early + d) (.inl (c, t)) := by
  let L := early + d
  have hstart : j.val < L * (b.val + 1) := by
    rw [replayChunkIndex_inl_val, Fin.val_castAdd] at deadline
    rw [Nat.mul_succ]
    dsimp [L]
    omega
  obtain ⟨p, rfl⟩ := (replayChunkIndex n L).surjective j
  cases p with
  | inl x =>
      rcases x with ⟨c, t⟩
      refine ⟨c, t, ?_, rfl⟩
      by_contra! hn
      have h := Nat.mul_le_mul_left L (show b.val + 1 ≤ c.val from hn)
      rw [replayChunkIndex_inl_val] at hstart
      omega
  | inr t =>
      have h : L * (b.val + 1) ≤ L * (n / L) := Nat.mul_le_mul_left L b.isLt
      have ht : (replayChunkIndex n L (.inr t)).val = L * (n / L) + t.val := by
        change n / L * L + t.val = L * (n / L) + t.val
        rw [Nat.mul_comm (n / L) L]
      rw [ht] at hstart
      omega

variable [Nonempty Y]

/-- Read the complete current side block and the earlier side blocks to answer
all early targets in a full block. -/
noncomputable def replayEarlyDecode (decode : FiniteSideInformationDecoder n d M X Y)
    (msg : M) (b : Fin (n / (early + d)))
    (past : Prefix (fun _ : Fin (n / (early + d)) => Fin (early + d) → Y) b)
    (side : Fin (early + d) → Y) : Fin early → X := fun i =>
  decode msg (replayChunkIndex n (early + d) (.inl (b, Fin.castAdd d i))) (fun j _ =>
    match (replayChunkIndex n (early + d)).symm j with
    | .inl (c, t) =>
      if h : c < b then past c h t else side t
    | .inr _ => Classical.choice inferInstance)

/-- On a complete tape, the grouped decoder reproduces the original estimates
at each early target, since none of those deadlines enters a later block. -/
theorem replayEarlyDecode_eq (decode : FiniteSideInformationDecoder n d M X Y) (msg : M)
    (b : Fin (n / (early + d))) (y : Fin n → Y) (i : Fin early) :
    replayEarlyDecode decode msg b (restrict (replayChunk y) b) (replayChunk y b) i =
      decode msg (replayChunkIndex n (early + d) (.inl (b, Fin.castAdd d i))) (fun j _ => y j) := by
  classical
  unfold replayEarlyDecode
  congr 1
  funext j hj
  obtain ⟨c, t, hc, rfl⟩ := replayEarly_deadline hj
  simp only [Equiv.symm_apply_apply]
  rcases lt_or_eq_of_le hc with h | rfl
  · simp [h, restrict, replayChunk]
  · simp [replayChunk]

end SublogLookahead.Systems.Logging
