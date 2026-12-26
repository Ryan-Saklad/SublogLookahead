module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! # Divergence of refresh-window counts under sublogarithmic lookahead -/

namespace SublogLookahead.Systems.Logging

open Filter
open scoped Topology

/-- At any fixed positive refresh mass, sublogarithmic lookahead leaves a
diverging effective number of disjoint refresh windows. -/
theorem refresh_windows_diverge_of_sublogarithmic {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (d : ℕ → ℕ) (hd : Tendsto (fun n : ℕ => (d n : ℝ) / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) * θ^(d n + 1) / (d n + 1 : ℕ)) atTop atTop := by
  have logs : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ratio : Tendsto (fun n : ℕ => ((d n + 1 : ℕ) : ℝ) / Real.log n) atTop (𝓝 0) := by
    simpa [Nat.cast_add, add_div, one_div] using hd.add (tendsto_inv_atTop_zero.comp logs)
  let a := -Real.log θ
  have ha : 0 ≤ a := neg_nonneg.mpr (Real.log_nonpos hθ.le hθ₁)
  let c := min 1 (1 / (2 * (a+1)))
  have hc : 0 < c := lt_min zero_lt_one (by positivity)
  have approx : ∀ᶠ n : ℕ in atTop, Real.log n ≤ (n : ℝ)^(1/4 : ℝ) := by
    have o := isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)
    have bound : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ 1 * ‖x^(1/4:ℝ)‖ :=
      o.bound one_pos
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually bound]
      with n hn
    have hpow : 0 ≤ (n : ℝ)^(1/4:ℝ) := by positivity
    change ‖Real.log (n : ℝ)‖ ≤ 1 * ‖(n : ℝ)^(1/4:ℝ)‖ at hn
    simp only [one_mul, Real.norm_eq_abs, abs_of_nonneg hpow] at hn
    exact (le_abs_self _).trans hn
  have large : Tendsto (fun n : ℕ => (n : ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop_mono' _ _ large
  filter_upwards [ratio.eventually (Iio_mem_nhds hc), eventually_gt_atTop 1, approx] with n hn hn₁ happrox
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn₁)
  have hL : 0 < ((d n+1 : ℕ) : ℝ) := by positivity
  have hl₁ : ((d n+1 : ℕ) : ℝ) ≤ Real.log n := by
    apply (div_le_one hlog).mp
    exact (hn.trans_le (min_le_left _ _)).le
  have hl₂ : a * ((d n+1 : ℕ) : ℝ) ≤ (1/2) * Real.log n := by
    have hl : ((d n+1 : ℕ) : ℝ) / Real.log n ≤ 1 / (2*(a+1)) :=
      (hn.trans_le (min_le_right _ _)).le
    have h := (le_div_iff₀ (show 0 < 2*(a+1) by positivity)).mp hl
    rw [div_mul_eq_mul_div] at h
    have h' := (div_le_iff₀ hlog).mp h
    nlinarith
  have refresh : (n : ℝ)^(-1/2:ℝ) ≤ θ^(d n+1) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn₀, Real.rpow_def_of_pos hθ]
    apply Real.exp_le_exp.mpr
    dsimp [a] at hl₂
    linarith
  apply (le_div_iff₀ hL).mpr
  calc
    _ ≤ (n : ℝ)^(1/4:ℝ) * (n : ℝ)^(1/4:ℝ) :=
      mul_le_mul_of_nonneg_left (hl₁.trans happrox) (by positivity)
    _ = (n : ℝ)^(1/2:ℝ) := by rw [← Real.rpow_add hn₀]; norm_num
    _ = (n : ℝ) * (n : ℝ)^(-1/2:ℝ) := by
      conv_rhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn₀]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left refresh hn₀.le


end SublogLookahead.Systems.Logging
