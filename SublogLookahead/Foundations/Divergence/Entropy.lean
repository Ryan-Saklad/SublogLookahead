module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic

@[expose] public section

/-! # Shannon entropy of a finite distribution

`entropy p = -∑ i, p i * log (p i)` is the Shannon entropy in nats of a finite weight
vector `p : α → ℝ`, with the convention `0 * log 0 = 0` (it is `∑ i, negMulLog (p i)`).
`entropyBits p = -∑ i, p i * logb 2 (p i)` is the same quantity in bits;
`entropyBits_eq_entropy_div_log_two` relates the two units.

`conditionalEntropy J` is the conditional entropy `H(B | A)` in nats of a joint table
`J : α → β → ℝ` (rows indexed by the conditioning variable), written
`∑ a, ∑ b, J a b * log ((∑ b', J a b') / J a b)`. For a nonnegative table it equals the
row-mass-weighted average of the entropies of the normalised rows
(`conditionalEntropy_eq_sum_entropy`), and the chain rule
`H(A, B) = H(A) + H(B | A)` holds (`entropy_uncurry_eq_add`).

The definitions are stated for arbitrary real vectors; the lemmas carry the
nonnegativity and normalisation hypotheses they use. -/

namespace SublogLookahead.Foundations.Divergence

open Real Finset

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Shannon entropy in nats: `H(p) = ∑ i, negMulLog (p i) = -∑ i, p i * log (p i)`. -/
def entropy (p : α → ℝ) : ℝ := ∑ i, negMulLog (p i)

/-- Shannon entropy in bits: `-∑ i, p i * logb 2 (p i)`. -/
def entropyBits (p : α → ℝ) : ℝ := -∑ i, p i * logb 2 (p i)

theorem entropy_eq_neg_sum (p : α → ℝ) : entropy p = -∑ i, p i * log (p i) := by
  simp [entropy, negMulLog, Finset.sum_neg_distrib]

/-- Bits are nats divided by `log 2`. -/
theorem entropyBits_eq_entropy_div_log_two (p : α → ℝ) :
    entropyBits p = entropy p / log 2 := by
  rw [entropyBits, entropy_eq_neg_sum, neg_div, Finset.sum_div]
  simp [logb, mul_div_assoc]

theorem entropy_eq_entropyBits_mul_log_two (p : α → ℝ) :
    entropy p = entropyBits p * log 2 := by
  rw [entropyBits_eq_entropy_div_log_two, div_mul_cancel₀ _ (log_pos one_lt_two).ne']

theorem entropyBits_eq_sum_negMulLog (p : α → ℝ) :
    entropyBits p = (∑ i, negMulLog (p i)) / log 2 :=
  entropyBits_eq_entropy_div_log_two p

/-- The entropy of a table, read as a law on pairs, sums over rows and columns. -/
theorem entropy_uncurry (J : α → β → ℝ) :
    entropy (Function.uncurry J) = ∑ a, ∑ b, negMulLog (J a b) := by
  rw [entropy, Fintype.sum_prod_type]; rfl

theorem continuous_entropy : Continuous (entropy : (α → ℝ) → ℝ) := by
  unfold entropy; fun_prop

theorem continuous_entropyBits : Continuous (entropyBits : (α → ℝ) → ℝ) := by
  have : (entropyBits : (α → ℝ) → ℝ) = fun p => entropy p / log 2 :=
    funext entropyBits_eq_entropy_div_log_two
  rw [this]; exact continuous_entropy.div_const _

theorem entropy_nonneg {p : α → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) :
    0 ≤ entropy p :=
  Finset.sum_nonneg fun i _ => negMulLog_nonneg (h0 i) (h1 i)

theorem entropyBits_nonneg {p : α → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) :
    0 ≤ entropyBits p := by
  rw [entropyBits_eq_entropy_div_log_two]
  exact div_nonneg (entropy_nonneg h0 h1) (log_pos one_lt_two).le

/-- Relabelling the outcomes by a bijection does not change the entropy. -/
theorem entropy_comp_equiv (e : β ≃ α) (p : α → ℝ) : entropy (p ∘ e) = entropy p :=
  Fintype.sum_equiv e _ _ fun _ => rfl

/-- Conditional entropy `H(B | A)` in nats of a joint table `J a b`. -/
def conditionalEntropy (J : α → β → ℝ) : ℝ :=
  ∑ a, ∑ b, J a b * log ((∑ b', J a b') / J a b)

/-- Conditional entropy in bits. -/
def conditionalEntropyBits (J : α → β → ℝ) : ℝ := conditionalEntropy J / log 2

/-- Chain rule: the joint entropy is the entropy of the row marginal plus the
conditional entropy of the column given the row. -/
theorem entropy_uncurry_eq_add {J : α → β → ℝ} (hJ : ∀ a b, 0 ≤ J a b) :
    entropy (Function.uncurry J) = entropy (fun a => ∑ b, J a b) + conditionalEntropy J := by
  rw [entropy, conditionalEntropy, Fintype.sum_prod_type, entropy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  set r := ∑ b, J a b
  have hr : 0 ≤ r := Finset.sum_nonneg fun b _ => hJ a b
  have row : negMulLog r = ∑ b, -(J a b * log r) := by
    rw [negMulLog, Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
  rw [row, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Function.uncurry_apply_pair]
  rcases (hJ a b).eq_or_lt with h | h
  · simp [← h]
  · have hb : J a b ≤ r := Finset.single_le_sum (fun b _ => hJ a b) (Finset.mem_univ b)
    rw [log_div (h.trans_le hb).ne' h.ne', negMulLog]
    ring

/-- For a nonnegative table, conditional entropy is the row-mass-weighted average of
the entropies of the normalised rows. -/
theorem conditionalEntropy_eq_sum_entropy {J : α → β → ℝ} (hJ : ∀ a b, 0 ≤ J a b) :
    conditionalEntropy J = ∑ a, (∑ b, J a b) * entropy (fun b => J a b / ∑ b', J a b') := by
  rw [conditionalEntropy]
  refine Finset.sum_congr rfl fun a _ => ?_
  set r := ∑ b, J a b
  have hr : 0 ≤ r := Finset.sum_nonneg fun b _ => hJ a b
  rcases hr.eq_or_lt with h0 | hpos
  · have zero : ∀ b, J a b = 0 := fun b =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hJ a b)).mp h0.symm b (Finset.mem_univ b)
    simp [zero, ← h0]
  · rw [entropy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hinv : log (r / J a b) = -log (J a b / r) := by rw [← log_inv, inv_div]
    rw [negMulLog, hinv]
    field_simp

theorem conditionalEntropy_nonneg {J : α → β → ℝ} (hJ : ∀ a b, 0 ≤ J a b) :
    0 ≤ conditionalEntropy J := by
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  rcases (hJ a b).eq_or_lt with h | h
  · simp [← h]
  · have hb : J a b ≤ ∑ b', J a b' :=
      Finset.single_le_sum (fun b _ => hJ a b) (Finset.mem_univ b)
    exact mul_nonneg h.le (log_nonneg ((one_le_div h).mpr hb))

end

end SublogLookahead.Foundations.Divergence
