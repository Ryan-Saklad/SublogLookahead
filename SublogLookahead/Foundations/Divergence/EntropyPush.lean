module

public import SublogLookahead.Foundations.Divergence.Entropy
public import SublogLookahead.Foundations.Probability.Coupling
public import SublogLookahead.Foundations.Probability.Product

@[expose] public section

/-! # Entropy under deterministic maps, zero-entropy criteria, and product additivity -/

namespace SublogLookahead.Foundations.Divergence

open Real Finset
open SublogLookahead.Foundations.Probability (pushMass IsProbVec tensor tensor_sum)

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

section Zero

/-- A nonnegative table has zero conditional entropy exactly when every row has at most one
positive entry, that is, the column is a function of the row on the support. -/
theorem conditionalEntropy_eq_zero_iff {J : α → β → ℝ} (hJ : ∀ a b, 0 ≤ J a b) :
    conditionalEntropy J = 0 ↔ ∀ a b b', 0 < J a b → 0 < J a b' → b = b' := by
  have term_nonneg (a : α) (b : β) : 0 ≤ J a b * log ((∑ b', J a b') / J a b) := by
    rcases (hJ a b).eq_or_lt with h | h
    · simp [← h]
    · have hb : J a b ≤ ∑ b', J a b' := single_le_sum (fun b _ => hJ a b) (mem_univ b)
      exact mul_nonneg h.le (log_nonneg ((one_le_div h).mpr hb))
  have zero_iff : conditionalEntropy J = 0 ↔
      ∀ a b, J a b * log ((∑ b', J a b') / J a b) = 0 := by
    rw [conditionalEntropy,
      sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun b _ => term_nonneg a b]
    refine forall_congr' fun a => ?_
    rw [sum_eq_zero_iff_of_nonneg fun b _ => term_nonneg a b]
    simp
  rw [zero_iff]
  constructor
  · intro h a b b' hb hb'
    by_contra hne
    have hlog : log ((∑ c, J a c) / J a b) = 0 := (mul_eq_zero.1 (h a b)).resolve_left hb.ne'
    have hge : J a b + J a b' ≤ ∑ c, J a c :=
      add_le_sum (fun i _ => hJ a i) (mem_univ _) (mem_univ _) hne
    have hpos : 0 < (∑ c, J a c) / J a b := div_pos (by linarith) hb
    rcases log_eq_zero.1 hlog with h0 | h1 | hm
    · linarith
    · rw [div_eq_one_iff_eq hb.ne'] at h1
      linarith
    · linarith
  · intro h a b
    rcases (hJ a b).eq_or_lt with h0 | hpos
    · simp [← h0]
    have hrow : ∑ c, J a c = J a b := by
      rw [sum_eq_single b]
      · intro c _ hne
        rcases (hJ a c).eq_or_lt with h0 | hc
        · exact h0.symm
        · exact absurd (h a c b hc hpos) hne
      · simp
    simp [hrow, div_self hpos.ne']

/-- A probability vector has zero entropy exactly when it has at most one positive entry. -/
theorem entropy_eq_zero_iff {p : α → ℝ} (hp : IsProbVec p) :
    entropy p = 0 ↔ ∀ a b, 0 < p a → 0 < p b → a = b := by
  have one_row : conditionalEntropy (fun (_ : Unit) => p) = entropy p := by
    rw [conditionalEntropy_eq_sum_entropy fun _ => hp.nonneg]
    simp [hp.sum_eq_one]
  rw [← one_row, conditionalEntropy_eq_zero_iff fun _ => hp.nonneg]
  exact ⟨fun h => h (), fun h _ => h⟩

end Zero

section Maps

variable [DecidableEq β]

/-- Chain rule for a map: `H(p) = H(f_* p) + H(p | f)`, the conditional entropy taken over
the fiber table of `f`. -/
theorem entropy_eq_entropy_pushMass_add (f : α → β) {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) :
    entropy p = entropy (pushMass f p) +
      conditionalEntropy (fun b a => if f a = b then p a else 0) := by
  have hJ (b : β) (a : α) : 0 ≤ (if f a = b then p a else 0) := by split <;> simp [hp]
  have chain := entropy_uncurry_eq_add hJ
  have joint : entropy (Function.uncurry fun b a => if f a = b then p a else 0) = entropy p := by
    rw [entropy_uncurry, sum_comm, entropy]
    refine sum_congr rfl fun a _ => ?_
    simp only [apply_ite negMulLog, negMulLog_zero, sum_ite_eq, mem_univ, ite_true]
  rw [joint] at chain
  exact chain

/-- Entropy cannot increase under a deterministic map. -/
theorem entropy_pushMass_le (f : α → β) {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) :
    entropy (pushMass f p) ≤ entropy p := by
  rw [entropy_eq_entropy_pushMass_add f hp]
  exact le_add_of_nonneg_right
    (conditionalEntropy_nonneg fun b a => by split <;> simp [hp])

/-- The conditional entropy of the fiber table vanishes exactly when the map is injective on
the support. -/
theorem conditionalEntropy_fiber_eq_zero_iff (f : α → β) {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) :
    conditionalEntropy (fun b a => if f a = b then p a else 0) = 0 ↔
      Set.InjOn f {a | 0 < p a} := by
  rw [conditionalEntropy_eq_zero_iff fun b a => by split <;> simp [hp]]
  constructor
  · intro h a1 ha1 a2 ha2 heq
    refine h (f a1) a1 a2 (by simpa using ha1) ?_
    simpa [heq] using ha2
  · intro hinj b a a' ha ha'
    split_ifs at ha with h1
    · split_ifs at ha' with h2
      · exact hinj ha ha' (h1.trans h2.symm)
      · exact absurd ha' (lt_irrefl 0)
    · exact absurd ha (lt_irrefl 0)

/-- Entropy is preserved by a map exactly when the map is injective on the support. -/
theorem entropy_pushMass_eq_iff (f : α → β) {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) :
    entropy (pushMass f p) = entropy p ↔ Set.InjOn f {a | 0 < p a} := by
  rw [← conditionalEntropy_fiber_eq_zero_iff f hp, entropy_eq_entropy_pushMass_add f hp]
  constructor <;> intro h <;> linarith

/-- The chain rule for a map in bits. -/
theorem entropyBits_eq_entropyBits_pushMass_add (f : α → β) {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) :
    entropyBits p = entropyBits (pushMass f p) +
      conditionalEntropyBits (fun b a => if f a = b then p a else 0) := by
  rw [entropyBits_eq_entropy_div_log_two, entropyBits_eq_entropy_div_log_two,
    conditionalEntropyBits, entropy_eq_entropy_pushMass_add f hp, add_div]

/-- Entropy in bits cannot increase under a deterministic map. -/
theorem entropyBits_pushMass_le (f : α → β) {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) :
    entropyBits (pushMass f p) ≤ entropyBits p := by
  rw [entropyBits_eq_entropy_div_log_two, entropyBits_eq_entropy_div_log_two]
  exact div_le_div_of_nonneg_right (entropy_pushMass_le f hp) (log_pos one_lt_two).le

end Maps

section MapsBits

variable [DecidableEq β]

/-- Entropy in bits is preserved by a map exactly when the map is injective on the support. -/
theorem entropyBits_pushMass_eq_iff (f : α → β) {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) :
    entropyBits (pushMass f p) = entropyBits p ↔ Set.InjOn f {a | 0 < p a} := by
  rw [entropyBits_eq_entropy_div_log_two, entropyBits_eq_entropy_div_log_two,
    div_left_inj₀ (log_pos one_lt_two).ne']
  exact entropy_pushMass_eq_iff f hp

end MapsBits

section Products

/-- Entropy is additive on independent pairs:
`H(p ⊗ p') = (∑ p') H(p) + (∑ p) H(p')`, with no hypotheses. -/
theorem entropy_prod (p : α → ℝ) (p' : β → ℝ) :
    entropy (fun z : α × β => p z.1 * p' z.2) =
      (∑ b, p' b) * entropy p + (∑ a, p a) * entropy p' := by
  rw [entropy, Fintype.sum_prod_type]
  simp only [negMulLog_mul, sum_add_distrib]
  rw [sum_comm (f := fun a b => p' b * negMulLog (p a))]
  simp_rw [← mul_sum]
  rw [← sum_mul, ← sum_mul, entropy, entropy]

variable {I : Type*} {V : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)]

/-- Under a product of normalized coordinate laws, a function of one coordinate has the
expectation it has under that coordinate's law. -/
theorem sum_tensor_mul_apply (p : (i : I) → V i → ℝ) (norm : ∀ j, ∑ a, p j a = 1) (i : I)
    (g : V i → ℝ) : ∑ r, tensor p r * g (r i) = ∑ a, p i a * g a := by
  let F : (j : I) → V j → ℝ := Function.update p i fun a => p i a * g a
  have pointwise (r : ∀ j, V j) : tensor p r * g (r i) = tensor F r := by
    unfold tensor
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => F j (r j)) (mem_univ i)]
    have rest : ∏ j ∈ univ.erase i, F j (r j) = ∏ j ∈ univ.erase i, p j (r j) :=
      prod_congr rfl fun j hj => by
        simp [F, Function.update_of_ne (ne_of_mem_erase hj)]
    rw [rest]
    simp only [F, Function.update_self]
    ring
  simp_rw [pointwise]
  rw [tensor_sum, ← mul_prod_erase _ _ (mem_univ i)]
  have rest : ∏ j ∈ univ.erase i, ∑ a, F j a = 1 :=
    prod_eq_one fun j hj => by
      simp [F, Function.update_of_ne (ne_of_mem_erase hj), norm j]
  rw [rest, mul_one]
  simp [F]

/-- Entropy of a product of normalized coordinate laws is the sum of the coordinate
entropies. -/
theorem entropy_tensor (p : (i : I) → V i → ℝ) (norm : ∀ i, ∑ a, p i a = 1) :
    entropy (tensor p) = ∑ i, entropy (p i) := by
  have term (r : ∀ i, V i) :
      negMulLog (tensor p r) = ∑ i, tensor p r * -log (p i (r i)) := by
    rw [← mul_sum]
    rcases eq_or_ne (tensor p r) 0 with h | h
    · simp [h]
    have hp (i : I) : p i (r i) ≠ 0 := (prod_ne_zero_iff.1 h) i (mem_univ i)
    rw [negMulLog, sum_neg_distrib]
    unfold tensor
    rw [log_prod fun i _ => hp i]
    ring
  rw [entropy]
  simp_rw [term]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_tensor_mul_apply p norm i (fun a => -log (p i a)), entropy]
  refine sum_congr rfl fun a _ => ?_
  rw [negMulLog]
  ring

end Products

end

end SublogLookahead.Foundations.Divergence
