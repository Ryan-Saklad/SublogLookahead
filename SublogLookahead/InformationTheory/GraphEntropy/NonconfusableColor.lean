module

public import SublogLookahead.InformationTheory.GraphEntropy.NonconfusableColorStatement
public import SublogLookahead.Foundations.Divergence.EntropyPush

@[expose] public section

/-! # Zero-lookahead decoding from a smaller-entropy color word -/

namespace SublogLookahead.InformationTheory.GraphEntropy

open Foundations.Divergence Foundations.Probability

/-- Merge the two nonconfusable inputs into one color. Positive source mass on both
inputs gives strict entropy reduction, and their disjoint output supports resolve
the merged color with the current output. -/
theorem nonconfusableColor : NonconfusableColor := by
  classical
  intro X Y _ _ p hp K a b hab ha hb hdisjoint
  let color (x : X) : X := if x = a then b else x
  let decode (c : X) (y : Y) : X := if c = b ∧ 0 < K a y then a else c
  refine ⟨color, decode, ⟨pushMass_nonneg color hp.nonneg, (pushMass_sum color p).trans
    hp.sum_eq_one⟩, ?_, ?_⟩
  · refine lt_of_le_of_ne (entropyBits_pushMass_le color hp.nonneg) ?_
    intro he
    have hinj := (entropyBits_pushMass_eq_iff color hp.nonneg).mp he
    exact hab (hinj ha hb (by simp [color]))
  · intro x y hxy
    by_cases hxa : x = a
    · subst x
      simp [color, decode, hxy]
    by_cases hxb : x = b
    · subst x
      have hya : ¬ 0 < K a y := fun hay => hdisjoint y hay hxy
      simp [color, decode, hya]
    · simp [color, decode, hxa, hxb]

/-- Lift a symbol decoder to any fixed-message block code for the color word.
On supported source-side pairs, source block error implies color block error.
The code can decode the color word before any side outputs arrive. -/
theorem color_block_error_subset {X Y M : Type*} {n : ℕ} {K : X → Y → ℝ}
    {color : X → X} {decode : X → Y → X}
    (correct : ∀ x y, 0 < K x y → decode (color x) y = x)
    (encode : (Fin n → X) → M) (decodeColors : M → Fin n → X) :
    {xy : (Fin n → X) × (Fin n → Y) |
      (∀ i, 0 < K (xy.1 i) (xy.2 i)) ∧
        (fun i => decode (decodeColors (encode (color ∘ xy.1)) i) (xy.2 i)) ≠ xy.1} ⊆
    {xy : (Fin n → X) × (Fin n → Y) |
      decodeColors (encode (color ∘ xy.1)) ≠ color ∘ xy.1} := by
  intro xy hxy hword
  obtain ⟨hpos, herror⟩ := hxy
  apply herror
  funext i
  exact (congrArg (fun word => decode (word i) (xy.2 i)) hword).trans
    (correct (xy.1 i) (xy.2 i) (hpos i))

end SublogLookahead.InformationTheory.GraphEntropy
