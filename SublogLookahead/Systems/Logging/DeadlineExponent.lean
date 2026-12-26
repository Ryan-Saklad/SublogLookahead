module

public import SublogLookahead.Systems.Logging.DeadlineExponentialStatement
public import Mathlib.Tactic

@[expose] public section

/-! Choosing the block size and the tilt for a uniform success bound. -/

namespace SublogLookahead.Systems.Logging

namespace DeadlineMoment

/-- Convert a gap from the rate per letter to an exponent. The entropy of the
interior block can fall short by the cost of the d late letters, and the
discarded final suffix has length below k. -/
theorem rate_exponent_le {k n d B L R H m δ α : ℝ}
    (hk : 0 < k) (hn : 0 ≤ n) (hd : d ≤ k) (hB : 0 ≤ B)
    (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (whole : B*k ≤ n) (tail : n ≤ B*k + k)
    (entropy : H ≤ k*L) (budget : k*R ≤ H + d*L)
    (gap : m ≤ n*(R - 4*δ))
    (late : d*L + Real.log 2 ≤ k*δ)
    (penalty : α*k*L^2 ≤ δ) (offset : 2*(α*k)*L ≤ Real.log 2) :
    α / (1+α) * (m + B*Real.log 2 - B*(H - α*(k*L)^2/2)) ≤
      Real.log 2 - α*n*δ := by
  have rate : R ≤ 2*L := by
    apply (mul_le_mul_iff_right₀ hk).mp
    linarith only [budget, entropy, mul_le_mul_of_nonneg_right hd hL]
  have excess : (n-B*k)*R ≤ 2*k*L := by
    calc
      _ ≤ (n-B*k)*(2*L) := mul_le_mul_of_nonneg_left rate (sub_nonneg.mpr whole)
      _ ≤ k*(2*L) := mul_le_mul_of_nonneg_right (by linarith only [tail]) (by positivity)
      _ = _ := by ring
  have variance : α*(k*L)^2/2 ≤ k*δ := by
    linarith only [mul_le_mul_of_nonneg_left penalty hk.le, mul_nonneg hk.le hδ]
  have estimate : m + B*Real.log 2 - B*(H - α*(k*L)^2/2) ≤ 2*k*L - 2*n*δ := by
    linarith only [gap, excess, mul_le_mul_of_nonneg_left late hB,
      mul_le_mul_of_nonneg_left variance hB, mul_le_mul_of_nonneg_left budget hB,
      mul_le_mul_of_nonneg_right whole hδ]
  have den : 0 < 1 + α := by positivity
  have less : α / (1+α) ≤ α := (div_le_self hα (by linarith))
  have more : α ≤ 2 * (α / (1+α)) := by
    rw [← mul_div_assoc, le_div_iff₀ den]
    nlinarith only [mul_le_mul_of_nonneg_left hα₁ hα]
  refine (mul_le_mul_of_nonneg_left estimate (by positivity : 0 ≤ α/(1+α))).trans ?_
  linarith only [offset, mul_le_mul_of_nonneg_right less (mul_nonneg hk.le hL),
    mul_le_mul_of_nonneg_right more (mul_nonneg hn hδ)]

/-- The resulting bound has a constant independent of the side alphabet,
the particular channel and both integer lengths. Here b is the overlap floor
through the first disputed deadline. -/
theorem uniform_exponent_le {J k d n : ℕ} {b D L R H m δ : ℝ}
    (hk : k = J*(d+1)) (hJ : 0 < J) (hL : 0 < L) (hδ : 0 < δ)
    (size : L + Real.log 2 ≤ (J : ℝ)*δ)
    (hD : 0 < D) (hD₁ : D ≤ 1) (charge : 2*D*L ≤ Real.log 2) (tilt : D*L^2 ≤ δ)
    (hb : 0 < b) (hb₁ : b ≤ 1)
    (entropy : H ≤ (k:ℝ)*L) (budget : (k:ℝ)*R ≤ H + (d+1 : ℝ)*L)
    (gap : m ≤ (n:ℝ)*(R-4*δ)) :
    let α := D*b / (k:ℝ)
    0 ≤ α ∧ α*(k*L) ≤ b/2 ∧
    Real.exp (α / (1+α) * (m + (n/k : ℕ)*Real.log 2 -
      (n/k : ℕ)*(H - α*(k*L)^2/2))) ≤
      2 * Real.exp (-(D*δ / (J:ℝ)) * n * b / (d+1 : ℝ)) := by
  let α := D*b / (k:ℝ)
  have hk' : 0 < k := by rw [hk]; exact Nat.mul_pos hJ (Nat.succ_pos d)
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk'
  have hjr : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hαk : α * k = D*b := div_mul_cancel₀ _ hkr.ne'
  have hα₁ : α ≤ 1 := by
    have one : (1:ℝ) ≤ k := by exact_mod_cast hk'
    exact (div_le_iff₀ hkr).mpr (by linarith only [one, mul_le_mul_of_nonneg_left hb₁ hD.le, hD₁])
  have offset : 2*(α*k)*L ≤ Real.log 2 := by
    rw [hαk]
    linarith only [charge, mul_le_mul_of_nonneg_right hb₁ (mul_pos hD hL).le]
  have penalty : α*k*L^2 ≤ δ := by
    rw [hαk]
    linarith only [tilt, mul_le_mul_of_nonneg_right hb₁ (mul_pos hD (sq_pos_of_pos hL)).le]
  have hd : d+1 ≤ k := by
    rw [hk]
    have := Nat.mul_le_mul_right (d+1) (show 1 ≤ J from hJ)
    omega
  have late : (d+1 : ℝ)*L + Real.log 2 ≤ (k:ℝ)*δ := by
    rw [hk, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ (d+1 : ℝ)),
      mul_nonneg (Nat.cast_nonneg d) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le]
  have whole : (n/k : ℕ)*(k:ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n k
  have tail : (n:ℝ) ≤ (n/k : ℕ)*(k:ℝ) + k := by
    exact_mod_cast (show n ≤ n/k*k+k by
      have h := Nat.mod_add_div n k
      rw [Nat.mul_comm] at h
      have := Nat.mod_lt n hk'
      omega)
  have raw := rate_exponent_le hkr (Nat.cast_nonneg n) (by exact_mod_cast hd : (d+1:ℝ) ≤ k)
    (Nat.cast_nonneg (n/k)) hL.le hδ.le hα hα₁ whole tail entropy budget gap late penalty offset
  refine ⟨hα, ?_, ?_⟩
  · change α * (k*L) ≤ b/2
    rw [← mul_assoc, hαk]
    have cost : 2*D*L ≤ 1 := by
      linarith only [charge, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul_of_nonneg_right cost hb.le]
  · refine (Real.exp_le_exp.mpr raw).trans (le_of_eq ?_)
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    congr 2
    dsimp [α]
    rw [hk, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp

end DeadlineMoment

end SublogLookahead.Systems.Logging
