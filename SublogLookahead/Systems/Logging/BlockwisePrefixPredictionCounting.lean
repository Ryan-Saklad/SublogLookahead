module

public import SublogLookahead.Systems.Logging.BlockwisePrefixPredictionStatement
public import SublogLookahead.Systems.Logging.FinitePrefixPredictionCounting

@[expose] public section

/-! # Early-block mistake counts

Fixing the late symbols in each block and the final tail reduces the count to
finite-alphabet prefix prediction on the early block words.
-/

namespace SublogLookahead.Systems.Logging

open Finset
open SublogLookahead.Foundations.Execution (Prefix restrict)
open scoped Classical

/-- Given the message, there are at most two mask choices per block, one
early word per mistake, one late word per block and one terminal tail. -/
theorem blockwise_prefix_prediction_small_error_card_le
    {A B T M : Type*} [Fintype A] [Fintype B] [Fintype T] [Fintype M] {m : ℕ}
    (anchor : A) (enc : ((Fin m → A × B) × T) → M)
    (predict : M → (i : Fin m) → Prefix (fun _ : Fin m => A × B) i → A) (k : ℕ) :
    ((univ.filter fun s => blockPrefixMistakes predict (enc s) s.1 < k).card : ℝ) ≤
      (Fintype.card M : ℝ) * 2^m * (Fintype.card A : ℝ)^k *
        ((Fintype.card B : ℝ)^m * Fintype.card T) := by
  let few (s : (Fin m → A × B) × T) := blockPrefixMistakes predict (enc s) s.1 < k
  let pack (b : (Fin m → B) × T) (a : Fin m → A) : (Fin m → A × B) × T :=
    (fun i => (a i, b.1 i), b.2)
  have hA : 1 ≤ (Fintype.card A : ℝ) := by
    have : Nonempty A := ⟨anchor⟩
    exact_mod_cast Fintype.card_pos (α := A)
  have hApos : 0 < (Fintype.card A : ℝ) := zero_lt_one.trans_le hA
  let z := (Fintype.card A : ℝ)⁻¹
  have hz : 0 < z := inv_pos.mpr hApos
  have hz₁ : z ≤ 1 := inv_le_one_of_one_le₀ hA
  let C : ℝ := (Fintype.card M : ℝ) * 2^m * (Fintype.card A : ℝ)^k
  have slice (b : (Fin m → B) × T) :
      ((univ.filter fun a => few (pack b a)).card : ℝ) ≤ C := by
    let pred (msg : M) (i : Fin m) (p : Prefix (fun _ : Fin m => A) i) :=
      predict msg i (fun j hj => (p j hj, b.1 j))
    have est := finite_prefix_prediction_small_error_card_le anchor (enc ∘ pack b) pred k z hz.le hz₁
    change ((univ.filter fun a => few (pack b a)).card : ℝ) * z^k ≤ _ at est
    have base : 1 + (Fintype.card A - 1 : ℕ) * z ≤ 2 := by
      have diff : ((Fintype.card A - 1 : ℕ) : ℝ) ≤ Fintype.card A :=
        Nat.cast_le.mpr (Nat.sub_le _ _)
      calc
        _ ≤ 1 + (Fintype.card A : ℝ) * z := by gcongr
        _ = 2 := by norm_num [z, hApos.ne']
    have est' := est.trans (show (Fintype.card M : ℝ) *
      (1 + (Fintype.card A - 1 : ℕ) * z)^m ≤ (Fintype.card M : ℝ) * 2^m by gcongr)
    simpa [C, z, inv_pow, div_inv_eq_mul] using (le_div_iff₀ (pow_pos hz k)).mpr est'
  let e : ((Fin m → B) × T) × (Fin m → A) ≃ (Fin m → A × B) × T :=
    (Equiv.prodComm _ _).trans <| (Equiv.prodAssoc _ _ _).symm.trans <|
      ((Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => A) (fun _ => B)).symm.prodCongr (Equiv.refl T))
  change ((univ.filter few).card : ℝ) ≤ _
  calc
    _ = ∑ s, if few s then (1 : ℝ) else 0 := (sum_boole _ _).symm
    _ = ∑ z : ((Fin m → B) × T) × (Fin m → A), if few (pack z.1 z.2) then (1 : ℝ) else 0 :=
      (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    _ = ∑ b : (Fin m → B) × T, ((univ.filter fun a => few (pack b a)).card : ℝ) := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun b _ => sum_boole (fun a => few (pack b a)) univ
    _ ≤ ∑ _b : (Fin m → B) × T, C := sum_le_sum fun b _ => slice b
    _ = _ := by simp [C, mul_comm, mul_left_comm, mul_assoc]

end SublogLookahead.Systems.Logging
