module

public import SublogLookahead.Systems.Logging.LookaheadPackingStrongConverseStatement
public import SublogLookahead.Systems.Logging.SublogarithmicGrowth
public import SublogLookahead.InformationTheory.GraphEntropy.PackingTypicality
public import SublogLookahead.Foundations.Probability.MassOverlap
public import Mathlib.Topology.Algebra.Order.Floor
import SublogLookahead.Foundations.Analysis.ElementaryBounds

@[expose] public section

/-! # Sublogarithmic deadline strong converse from typical graph packing -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Filter Real Finset
open Foundations.Probability Foundations.Divergence
open InformationTheory.GraphEntropy
open scoped Topology

open scoped Classical

noncomputable section

/-- A finite stochastic channel has a positive uniform floor for all its positive
row overlaps. The floor can also be chosen at most one. -/
theorem exists_positive_row_overlap_floor {X Y : Type*} [Fintype X] [Fintype Y]
    {K : X → Y → ℝ} (hK : IsRowStochastic K) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧
      ∀ x x', (∃ y, 0 < K x y ∧ 0 < K x' y) → β ≤ massOverlap (K x) (K x') := by
  let S := univ.image (fun p : X × X => massOverlap (K p.1) (K p.2))
  let T := insert 1 (S.filter fun r => 0 < r)
  have hT : T.Nonempty := ⟨1, mem_insert_self ..⟩
  let β := T.min' hT
  refine ⟨β, ?_, T.min'_le 1 (mem_insert_self ..), ?_⟩
  · have h := T.min'_mem hT
    rcases mem_insert.mp h with eq | h
    · change 0 < T.min' hT; rw [eq]; exact zero_lt_one
    · exact (mem_filter.mp h).2
  · intro x x' h
    apply T.min'_le
    refine mem_insert_of_mem (mem_filter.mpr ⟨mem_image.mpr ⟨(x,x'), mem_univ _, rfl⟩, ?_⟩)
    exact (massOverlap_pos_iff (hK.nonneg x) (hK.nonneg x')).mpr h


private theorem sublogarithmic_div_nat {k : ℕ → ℕ}
    (h : Tendsto (fun n : ℕ => (k n : ℝ) / log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  refine (by simpa using h.mul SublogLookahead.Foundations.Analysis.tendsto_log_natCast_div_natCast :
    Tendsto (fun n : ℕ => ((k n : ℝ) / log n) * (log n / (n : ℝ))) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  rw [← mul_div_assoc, div_mul_cancel₀ _ (Real.log_pos (by exact_mod_cast hn)).ne']

private theorem exists_early_schedule (d : ℕ → ℕ)
    (hd : Tendsto (fun n : ℕ => (d n : ℝ) / log n) atTop (𝓝 0)) {j : ℕ} (hj : 0 < j) :
    ∃ e : ℕ → ℕ, (∀ n, 0 < e n ∧ j ≤ e n ∧ j * d n ≤ e n) ∧
      Tendsto e atTop atTop ∧
      Tendsto (fun n : ℕ => (e n : ℝ) / log n) atTop (𝓝 0) := by
  let extra (n : ℕ) := ⌊√(log n)⌋₊
  let e (n : ℕ) := j * (d n + 1) + extra n
  have logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have sqrts : Tendsto (fun n : ℕ => √(log n)) atTop atTop := Real.tendsto_sqrt_atTop.comp logs
  have growth : Tendsto extra atTop atTop := tendsto_nat_floor_atTop.comp sqrts
  have extraSmall : Tendsto (fun n : ℕ => (extra n : ℝ) / log n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero.comp sqrts)
    · filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
      exact div_nonneg (Nat.cast_nonneg _) (log_pos (by exact_mod_cast hn)).le
    · filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
      have hlog : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hn)
      have hs := sqrt_pos.2 hlog
      apply (div_le_iff₀ hlog).mpr
      calc
        _ ≤ √(log n) := Nat.floor_le (sqrt_nonneg _)
        _ = (√(log n))⁻¹ * (√(log n))^2 := by
          field_simp [hs.ne']
        _ = (√(log n))⁻¹ * log n := by rw [sq_sqrt hlog.le]
  have jSmall : Tendsto (fun n : ℕ => (j : ℝ) / log n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp logs).const_mul (j : ℝ)
  refine ⟨e, fun n => ?_, tendsto_atTop_mono (fun n => Nat.le_add_left _ _) growth, ?_⟩
  · have eq : e n = j * d n + j + extra n := by simp [e, Nat.mul_add]
    omega
  · have h := ((hd.const_mul (j : ℝ)).add jSmall).add extraSmall
    simp only [mul_zero, add_zero] at h
    refine h.congr fun n => ?_
    dsimp only [e, Pi.add_apply]
    push_cast
    ring

private theorem overlap_penalty_div_nat {β : ℝ} (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (e : ℕ → ℕ) (he : Tendsto (fun n : ℕ => (e n : ℝ) / log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (e n : ℝ) / ((n : ℝ) * β^(e n))) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp (refresh_windows_diverge_of_sublogarithmic hβ hβ₁ e he))
  refine squeeze_zero' (.of_forall fun n => by positivity) ?_ h
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < β^(e n) := pow_pos hβ _
  change _ ≤ (((n : ℝ) * β^(e n + 1)) / ((e n + 1 : ℕ) : ℝ))⁻¹
  rw [inv_div, pow_succ, ← mul_assoc]
  push_cast
  apply (div_le_div_iff₀ (mul_pos hnr hp) (by positivity)).mpr
  calc
    _ ≤ (e n : ℝ) * ((n : ℝ) * β^(e n)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact mul_le_of_le_one_right (mul_nonneg hnr.le hp.le) hβ₁
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (mul_nonneg hnr.le hp.le)

private theorem variance_penalty_div_nat (V ε : ℝ) :
    Tendsto (fun n : ℕ => √((n : ℝ) * V / ε) / (n : ℝ)) atTop (𝓝 0) := by
  have grow : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_inv_atTop_zero.comp grow).const_mul (√(V / ε))
  refine (by simpa only [mul_zero, Function.comp_def] using h :
    Tendsto (fun n : ℕ => √(V / ε) * (√(n : ℝ))⁻¹) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs := (sqrt_pos.2 hnR).ne'
  calc
    _ = (√(n : ℝ) * √(V / ε)) / (√(n : ℝ))^2 := by
      field_simp [hs]
    _ = _ := by
      rw [sq_sqrt hnR.le]
      congr 1
      rw [mul_div_assoc, sqrt_mul hnR.le]

universe u v w

set_option maxHeartbeats 2000000 in
/-- The packing strong converse applies to arbitrary source-only messages and
arbitrary decoders satisfying the coordinate deadlines. -/
theorem finite_side_information_packing_strong_converse_of_finite
    (finiteConverse : FiniteSideInformationPackingConverse.{u, v, w}) :
    FiniteSideInformationPackingStrongConverse.{u, v, w} := by
  intro X Y _ _ _ _ _ _ P _ K hK G edges τ C hτ A hA d hd M _ enc dec r rate size
  obtain ⟨β, hβ, hβ₁, floor⟩ := exists_positive_row_overlap_floor hK
  have hNX : Nonempty X := nonempty_of_isProbabilityMeasure P
  have hC : 0 ≤ C := by
    obtain ⟨e, ⟨hA₀, hpack, _⟩, he⟩ := (hA.and (eventually_gt_atTop (0 : ℕ))).exists
    have hlog : 0 ≤ log (A e : ℝ) := log_nonneg (by exact_mod_cast hA₀)
    exact nonneg_of_mul_nonneg_right (hlog.trans hpack) (by exact_mod_cast he)
  let H := entropy (fun x => P.real {x})
  let gap := H - (r + C)
  let L := log (Fintype.card X)
  let V := ProbabilityTheory.variance (fun x => -log (P.real {x})) P
  have hgap : 0 < gap := sub_pos.mpr rate
  have hL : 0 ≤ L := log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card X from Fintype.card_pos))
  have hV : 0 ≤ V := ProbabilityTheory.variance_nonneg ..
  obtain ⟨j, hj⟩ := exists_nat_gt (4 * (log 2 + L) / gap)
  have hjpos : 0 < (j : ℝ) := lt_of_le_of_lt (by positivity) hj
  have jbudget : (log 2 + L) / (j : ℝ) < gap / 4 := by
    apply (div_lt_iff₀ hjpos).mpr
    have h := (div_lt_iff₀ hgap).mp hj
    linarith only [h]
  obtain ⟨e, ebound, egrowth, eratio⟩ := exists_early_schedule d hd (by exact_mod_cast hjpos)
  let B (n : ℕ) := n / (e n + d n)
  let t (n : ℕ) := n % (e n + d n)
  let a (n : ℕ) := 2 * (Fintype.card X : ℝ) * exp (-(2 * (e n : ℝ) * τ^2))
  let σ (n : ℕ) := finiteSideInformationBlockSuccess P hK (enc n) (dec n)
  refine tendsto_order.2 ⟨fun ε hε => .of_forall fun n => hε.trans_le measureReal_nonneg, ?_⟩
  intro ε hε
  let D := log (1 / ε)
  by_cases hε₁ : 1 < ε
  · exact .of_forall fun _ => measureReal_le_one.trans_lt hε₁
  have hD : 0 ≤ D := log_nonneg ((le_div_iff₀ hε).mpr (by simpa using le_of_not_gt hε₁))
  have tailZero : Tendsto (fun n : ℕ => (L * ((e n : ℝ) + (d n : ℝ))) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [add_div, mul_div_assoc, mul_add] using
      (((sublogarithmic_div_nat eratio).add (sublogarithmic_div_nat hd)).const_mul L)
  have atypZero : Tendsto (fun n : ℕ => L * a n / ε) atTop (𝓝 0) := by
    simpa [a] using (((tendsto_empiricalPackingTypical_bound X hτ).comp egrowth).const_mul L).div_const ε
  have divZero : Tendsto (fun n : ℕ => (2 * D) / (n : ℝ) +
      (2 * L * D) * ((e n : ℝ) / ((n : ℝ) * β^(e n)))) atTop (𝓝 0) := by
    have inv := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2 * D)
    simpa [div_eq_mul_inv, mul_assoc] using (inv.add
      ((overlap_penalty_div_nat hβ hβ₁ e eratio).const_mul (2 * L * D)))
  let residual (n : ℕ) := (L * ((e n : ℝ) + (d n : ℝ))) / (n : ℝ) +
    L * a n / ε + ((2 * D) / (n : ℝ) + (2 * L * D) * ((e n : ℝ) / ((n : ℝ) * β^(e n)))) +
      √((n : ℝ) * V / ε) / (n : ℝ)
  have vanish : Tendsto residual atTop (𝓝 0) := by
    simpa only [residual, add_zero] using (((tailZero.add atypZero).add divZero).add
      (variance_penalty_div_nat V ε))
  filter_upwards [vanish.eventually (Iio_mem_nhds (show 0 < gap / 2 by positivity)),
    size, egrowth.eventually hA, eventually_gt_atTop (0 : ℕ)] with n rem msg ⟨hAn, hpack, pack⟩ hn
  by_contra! hσ
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hσpos : 0 < σ n := hε.trans_le hσ
  have hjB : (B n : ℝ) * (j : ℝ) ≤ n := by
    exact_mod_cast ((Nat.mul_le_mul_left (B n) ((ebound n).2.1.trans (Nat.le_add_right _ _))).trans
      (Nat.div_mul_le_self n (e n + d n)))
  have hjBd : (B n : ℝ) * (d n : ℝ) * (j : ℝ) ≤ n := by
    exact_mod_cast (show B n * d n * j ≤ n by
      rw [Nat.mul_assoc, Nat.mul_comm (d n) j]
      exact ((Nat.mul_le_mul_left (B n) ((ebound n).2.2.trans (Nat.le_add_right _ _))).trans
        (Nat.div_mul_le_self n (e n + d n))))
  have vol : (B n : ℝ) * (e n : ℝ) ≤ n := by
    exact_mod_cast (((Nat.mul_le_mul_left (B n) (Nat.le_add_right (e n) (d n)))).trans
      (Nat.div_mul_le_self n (e n + d n)))
  have tail : L * (t n : ℝ) ≤ L * ((e n : ℝ) + (d n : ℝ)) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.mod_lt n (by have := (ebound n).1; omega : 0 < e n + d n)).le) hL
  have packing : (B n : ℝ) * log (A (e n) : ℝ) ≤ (n : ℝ) * C := by
    calc
      _ ≤ (B n : ℝ) * ((e n : ℝ) * C) := mul_le_mul_of_nonneg_left hpack (Nat.cast_nonneg _)
      _ = ((B n : ℝ) * (e n : ℝ)) * C := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right vol hC
  have buffer : (B n : ℝ) * log 2 + ((B n : ℝ) * (d n : ℝ)) * L ≤
      (n : ℝ) * (gap / 4) := by
    have h₁ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hjpos).mpr hjB) (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    have h₂ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hjpos).mpr hjBd) hL
    have h₃ := mul_le_mul_of_nonneg_left jbudget.le hnR.le
    calc
      _ ≤ (n : ℝ) / (j : ℝ) * log 2 + (n : ℝ) / (j : ℝ) * L := add_le_add h₁ h₂
      _ = (n : ℝ) * ((log 2 + L) / (j : ℝ)) := by ring
      _ ≤ _ := h₃
  have atyp : (e n : ℝ) * L * ((B n : ℝ) * a n / σ n) ≤ (n : ℝ) * (L * a n / ε) := by
    have ha : 0 ≤ L * a n := mul_nonneg hL (by dsimp [a]; positivity)
    calc
      _ = ((B n : ℝ) * (e n : ℝ)) * (L * a n / σ n) := by ring
      _ ≤ (n : ℝ) * (L * a n / σ n) :=
        mul_le_mul_of_nonneg_right vol (div_nonneg ha hσpos.le)
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ha hε hσ) hnR.le
  have logbound : log (1 / σ n) ≤ D :=
    log_le_log (by positivity) (div_le_div_of_nonneg_left zero_le_one hε hσ)
  have variance : √((n : ℝ) * V / σ n) ≤ √((n : ℝ) * V / ε) :=
    sqrt_le_sqrt (div_le_div_of_nonneg_left (mul_nonneg hnR.le hV) hε hσ)
  let x := 2 * (e n : ℝ) * L / β^(e n)
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (by positivity) hL) (pow_pos hβ _).le
  have kl : (1 + max 1 x) * log (1 / σ n) ≤ (n : ℝ) *
      ((2 * D) / (n : ℝ) + (2 * L * D) * ((e n : ℝ) / ((n : ℝ) * β^(e n)))) := by
    calc
      _ ≤ (1 + max 1 x) * D :=
        mul_le_mul_of_nonneg_left logbound (by linarith only [le_max_left 1 x])
      _ ≤ (2 + x) * D :=
        mul_le_mul_of_nonneg_right (by
          have hmax : max 1 x ≤ 1 + x := max_le (by linarith) (by linarith)
          linarith) hD
      _ = _ := by
        dsimp [x]
        field_simp [hnR.ne', (pow_pos hβ _).ne']
  have finite := finiteConverse P hK (ebound n).1 (enc n) (dec n)
    (G (e n)) (edges _) hβ hτ floor hAn pack hσpos
  change (n : ℝ) * H ≤ log (Fintype.card (M n)) + (B n : ℝ) * (log 2 + log (A (e n) : ℝ)) +
    ((B n : ℝ) * (d n : ℝ) + (t n : ℝ)) * L + (e n : ℝ) * L * ((B n : ℝ) * a n / σ n) +
    (1 + max 1 x) * log (1 / σ n) + √((n : ℝ) * V / σ n) at finite
  have rem' : (n : ℝ) * residual n < (n : ℝ) * (gap / 2) :=
    mul_lt_mul_of_pos_left rem hnR
  have rem_eq : (n : ℝ) * residual n = L * ((e n : ℝ) + (d n : ℝ)) +
      (n : ℝ) * (L * a n / ε) + (n : ℝ) *
        ((2 * D) / (n : ℝ) + (2 * L * D) * ((e n : ℝ) / ((n : ℝ) * β^(e n)))) +
        √((n : ℝ) * V / ε) := by
    dsimp [residual]
    field_simp [hnR.ne', hε.ne', (pow_pos hβ _).ne']
  rw [rem_eq] at rem'
  have positive := mul_pos hnR hgap
  dsimp only [gap] at buffer rem' positive
  linarith only [finite, msg, packing, buffer, tail, atyp, kl, variance, rem', positive]

end
end SublogLookahead.Systems.Logging
