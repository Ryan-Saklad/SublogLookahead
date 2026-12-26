module

public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! # Indexing a finite word into fixed-length chunks and a remainder tail -/

namespace SublogLookahead.Systems.Logging

/-- Index a complete block by its full chunks followed by its remainder. -/
def replayChunkIndex (n k : ℕ) :
    ((Fin (n / k) × Fin k) ⊕ Fin (n % k)) ≃ Fin n :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by
      simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div n k)))

theorem replayChunkIndex_inl_val {n k : ℕ} (c : Fin (n/k)) (i : Fin k) :
    (replayChunkIndex n k (.inl (c, i))).val = i.val + k * c.val := rfl

/-- Extract the coordinates of one full chunk. -/
def replayChunk {n k : ℕ} {A : Type*} (x : Fin n → A) (c : Fin (n/k)) : Fin k → A :=
  fun i => x (replayChunkIndex n k (.inl (c, i)))


end SublogLookahead.Systems.Logging
