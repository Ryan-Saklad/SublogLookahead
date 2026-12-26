module

public import SublogLookahead.Foundations.Divergence.KL
public import SublogLookahead.Foundations.Probability.Vector

@[expose] public section

/-! # KL divergence under a likelihood-ratio cap

If a probability vector `p` is at most `c` times `q` everywhere, then `KL(p ‖ q) ≤ log c`
(`kl_le_log_of_le_mul`): the max-divergence bounds the KL divergence. The cap needs no
normalization of `q`. It is the KL form of `chiSquare_le_of_le_mul`, and gives the success
conditioning bound `KL(q ‖ p) ≤ log (1/s)` when `s q ≤ p` and the pure-closeness bound
`KL(p ‖ q) ≤ ε` when `p ≤ e^ε q`. Equality holds when `p = c q` on the support of `p`.
Exact real arithmetic on finite types.
-/

namespace SublogLookahead.Foundations.Divergence

open Real Finset
open SublogLookahead.Foundations.Probability (IsProbVec)

variable {X : Type*} [Fintype X]

/-- **Max-divergence bounds KL.** A likelihood-ratio cap `p ≤ c q` with `c > 0` gives
`KL(p ‖ q) ≤ log c`. -/
theorem kl_le_log_of_le_mul {p q : X → ℝ} (hp : IsProbVec p) {c : ℝ} (hc : 0 < c)
    (cap : ∀ x, p x ≤ c * q x) : kl p q ≤ log c := by
  have atom (x : X) : p x * log (p x / q x) ≤ p x * log c := by
    rcases (hp.nonneg x).eq_or_lt with h | h
    · simp [← h]
    have hq : 0 < q x := pos_of_mul_pos_right (h.trans_le (cap x)) hc.le
    apply mul_le_mul_of_nonneg_left _ h.le
    apply log_le_log (div_pos h hq)
    rw [div_le_iff₀ hq]
    exact cap x
  exact (sum_le_sum (fun x _ => atom x)).trans_eq (by rw [← sum_mul, hp.sum_eq_one, one_mul])

end SublogLookahead.Foundations.Divergence
