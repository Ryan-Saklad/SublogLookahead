module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! # Elementary real-analysis bounds

Facts about real functions that several topics use, in exact real arithmetic.

* `abs_exp_sub_exp_le_of_le`: below a level `L`, the exponential is `exp L`-Lipschitz,
  `|exp s - exp t| ≤ exp L |s - t|` for `s, t ≤ L`; the two-sided form
  `abs_exp_sub_exp_le_of_abs_le` assumes `|s|, |t| ≤ L`.
* `tendsto_log_natCast_div_natCast`: `log n / n → 0`.
* Taylor remainders on a unit segment. For a map `φ` with derivative `J` along the segment
  from `x` to `x + v`, a linear drift `‖J (x + t v) - J x‖ ≤ C ‖v‖ t` gives
  `‖φ (x + v) - φ x - J x v‖ ≤ C ‖v‖² / 2`
  (`norm_taylor_remainder_le_of_deriv_drift`), and so does a second-derivative bound `C`
  (`norm_taylor_remainder_le_of_second_deriv`). On `ℝ` with scalar derivatives:
  `|F 1 - F 0 - F' 0| ≤ C / 2` when `|F''| ≤ C` on `[0, 1)`
  (`abs_taylor_remainder_unit_le`). The constant `1/2` is attained by `F t = C t² / 2`.
* `one_sub_prod_le_sum_one_sub`: for factors in `[0, 1]`, `1 - ∏ rᵢ ≤ ∑ (1 - rᵢ)` (the union
  bound for a product of success probabilities, the Weierstrass product inequality).
-/

namespace SublogLookahead.Foundations.Analysis

open Set Filter
open scoped Topology

/-! ### The exponential -/

/-- Below the level `L` the exponential is `exp L`-Lipschitz:
`|exp s - exp t| ≤ exp L |s - t|` for `s, t ≤ L`. -/
theorem abs_exp_sub_exp_le_of_le {s t L : ℝ} (hs : s ≤ L) (ht : t ≤ L) :
    |Real.exp s - Real.exp t| ≤ Real.exp L * |s - t| := by
  have bound : ∀ z ∈ Iic L, ‖Real.exp z‖ ≤ Real.exp L := by
    intro z hz
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
    exact Real.exp_le_exp.mpr hz
  have h := (convex_Iic L).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.exp) (f' := Real.exp) (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt)
    bound (show t ∈ Iic L from ht) (show s ∈ Iic L from hs)
  simpa only [Real.norm_eq_abs] using h

/-- On `[-L, L]` the exponential is `exp L`-Lipschitz. -/
theorem abs_exp_sub_exp_le_of_abs_le {s t L : ℝ} (hs : |s| ≤ L) (ht : |t| ≤ L) :
    |Real.exp s - Real.exp t| ≤ Real.exp L * |s - t| :=
  abs_exp_sub_exp_le_of_le (abs_le.mp hs).2 (abs_le.mp ht).2

/-! ### Logarithmic growth -/

/-- `log n / n → 0` along the natural numbers. -/
theorem tendsto_log_natCast_div_natCast :
    Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

/-! ### Taylor remainders on a unit segment -/

section Segment

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Linear drift of the derivative along the segment from `x` to `x + v` gives the
quadratic Taylor remainder with the factor one half:
`‖φ (x + v) - φ x - J x v‖ ≤ C ‖v‖² / 2`. -/
theorem norm_taylor_remainder_le_of_deriv_drift (φ : E → F) (J : E → E →L[ℝ] F)
    (x v : E) (C : ℝ) (hJ : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt φ (J (x + t • v)) (x + t • v))
    (drift : ∀ t ∈ Ico (0 : ℝ) 1, ‖J (x + t • v) - J x‖ ≤ C * ‖v‖ * t) :
    ‖φ (x + v) - φ x - J x v‖ ≤ C * ‖v‖ ^ 2 / 2 := by
  let line (t : ℝ) := x + t • v
  have path t : HasDerivAt line v t := by
    simpa only [line, Pi.add_def, zero_add, one_smul] using
      (hasDerivAt_const t x).add ((hasDerivAt_id' t).smul_const v)
  let R (t : ℝ) := φ (line t) - φ x - t • J x v
  have dR t (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt R ((J (line t) - J x) v) t := by
    have hd : HasDerivAt (fun s => φ (line s)) (J (line t) v) t :=
      (hJ t ht).comp_hasDerivAt t (path t)
    simpa only [R, line, Pi.sub_def, one_smul, sub_apply] using
      (hd.sub_const (φ x)).sub ((hasDerivAt_id' t).smul_const (J x v))
  have dB (t : ℝ) : HasDerivAt (fun s : ℝ => C * ‖v‖ ^ 2 / 2 * s ^ 2) (C * ‖v‖ ^ 2 * t) t := by
    convert ((hasDerivAt_id' t).pow 2).const_mul (C * ‖v‖ ^ 2 / 2) using 1
    ring
  have est := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht => (dR t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dR t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (show ‖R 0‖ ≤ C * ‖v‖ ^ 2 / 2 * (0 : ℝ) ^ 2 by simp [R, line]) dB (by
      intro t ht
      calc
        _ ≤ ‖J (line t) - J x‖ * ‖v‖ := (J (line t) - J x).le_opNorm _
        _ ≤ (C * ‖v‖ * t) * ‖v‖ := mul_le_mul_of_nonneg_right (drift t ht) (norm_nonneg v)
        _ = _ := by ring)
  simpa [R, line] using est (x := 1) (by simp)

/-- A bound `C` on the second derivative along the segment from `x` to `x + v` gives
`‖φ (x + v) - φ x - J x v‖ ≤ C ‖v‖² / 2`. -/
theorem norm_taylor_remainder_le_of_second_deriv (φ : E → F) (J : E → E →L[ℝ] F)
    (H : E → E →L[ℝ] E →L[ℝ] F) (x v : E) (C : ℝ)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt φ (J (x + t • v)) (x + t • v))
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt J (H (x + t • v)) (x + t • v))
    (bound : ∀ t ∈ Ico (0 : ℝ) 1, ‖H (x + t • v)‖ ≤ C) :
    ‖φ (x + v) - φ x - J x v‖ ≤ C * ‖v‖ ^ 2 / 2 := by
  let line (t : ℝ) := x + t • v
  have path t : HasDerivAt line v t := by
    simpa only [line, Pi.add_def, zero_add, one_smul] using
      (hasDerivAt_const t x).add ((hasDerivAt_id' t).smul_const v)
  have dJ t (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => J (line s)) (H (line t) v) t := (hH t ht).comp_hasDerivAt t (path t)
  have lip := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (dJ t ht).hasDerivWithinAt) (fun t ht =>
      ((H (line t)).le_opNorm v).trans (mul_le_mul_of_nonneg_right (bound t ht) (norm_nonneg v)))
  apply norm_taylor_remainder_le_of_deriv_drift φ J x v C hJ
  intro t ht
  simpa [line] using lip t (Ico_subset_Icc_self ht)

end Segment

/-- Scalar Taylor remainder on `[0, 1]`: if `F` has derivative `F'` and `F'` has derivative
`F''` on `[0, 1]`, and `|F''| ≤ C` on `[0, 1)`, then `|F 1 - F 0 - F' 0| ≤ C / 2`. -/
theorem abs_taylor_remainder_unit_le {F F' F'' : ℝ → ℝ} (C : ℝ)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (F' t) t)
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F' (F'' t) t)
    (bound : ∀ t ∈ Ico (0 : ℝ) 1, |F'' t| ≤ C) :
    |F 1 - F 0 - F' 0| ≤ C / 2 := by
  let R (t : ℝ) := F t - F 0 - t * F' 0
  have dR (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt R (F' t - F' 0) t := by
    simpa only [R, Pi.sub_def, id_eq, one_mul] using
      ((h₁ t ht).sub_const (F 0)).sub ((hasDerivAt_id' t).mul_const (F' 0))
  have dB (t : ℝ) : HasDerivAt (fun u => C / 2 * u ^ 2) (C * t) t := by
    convert ((hasDerivAt_id' t).pow 2).const_mul (C / 2) using 1
    ring
  have lip := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := F') (f' := F'') (a := (0 : ℝ)) (b := 1) (C := C)
    (fun t ht => (h₂ t ht).hasDerivWithinAt)
    (fun t ht => by simpa only [Real.norm_eq_abs] using bound t ht)
  have est := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht => (dR t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dR t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (show ‖R 0‖ ≤ C / 2 * (0 : ℝ) ^ 2 by simp [R]) dB (by
      intro t ht
      simpa using lip t (Ico_subset_Icc_self ht))
  simpa [R, Real.norm_eq_abs] using est (x := 1) (by simp)

/-- For factors in `[0, 1]`, `1 - ∏ rᵢ ≤ ∑ (1 - rᵢ)`: the failure probability of a product of
independent successes is at most the sum of the single failure probabilities. -/
theorem one_sub_prod_le_sum_one_sub {I : Type*} (S : Finset I) (r : I → ℝ)
    (lo : ∀ i ∈ S, 0 ≤ r i) (hi : ∀ i ∈ S, r i ≤ 1) :
    1 - ∏ i ∈ S, r i ≤ ∑ i ∈ S, (1 - r i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have prev := ih (fun i h => lo i (Finset.mem_insert_of_mem h))
      (fun i h => hi i (Finset.mem_insert_of_mem h))
    have ceiling : ∏ i ∈ S, r i ≤ 1 := Finset.prod_le_one₀
      (fun i h => lo i (Finset.mem_insert_of_mem h)) (fun i h => hi i (Finset.mem_insert_of_mem h))
    nlinarith [mul_nonneg (sub_nonneg.mpr (hi a (Finset.mem_insert_self _ _))) (sub_nonneg.mpr ceiling)]

end SublogLookahead.Foundations.Analysis
