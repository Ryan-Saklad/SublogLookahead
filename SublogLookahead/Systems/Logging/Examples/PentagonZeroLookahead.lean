module

public import SublogLookahead.Systems.Logging.Examples.PentagonChannel
public import SublogLookahead.Systems.Logging.FixedDeadlinePacking

@[expose] public section

/-! A fixed-deadline lower bound in the uniform pentagon channel. -/

namespace SublogLookahead.Systems.Logging.Examples

open MeasureTheory Finset Filter Foundations.Probability
open Foundations.Sequence (tapeLaw)
open scoped Topology

private theorem pentagon_overlap_floor (a b : ZMod 5)
    (overlap : ∃ y, 0 < pentagonChannel a y ∧ 0 < pentagonChannel b y) :
    1/2 ≤ massOverlap (pentagonChannel a) (pentagonChannel b) := by
  obtain ⟨y,ha,hb⟩ := overlap
  have value (x : ZMod 5) (h : 0 < pentagonChannel x y) : pentagonChannel x y = 1/2 := by
    by_cases hx : x = y ∨ x = y+1
    · simp [pentagonChannel, hx]
    · simp [pentagonChannel, hx] at h
  unfold massOverlap
  simpa only [value a ha, value b hb, min_self] using
    (Finset.single_le_sum
      (f := fun z => min (pentagonChannel a z) (pentagonChannel b z))
      (fun z _ => le_min ((pentagonChannel_stochastic.row a).nonneg z)
        ((pentagonChannel_stochastic.row b).nonneg z)) (Finset.mem_univ y))

private theorem pentagon_triple_has_edge :
    ∀ a b c : ZMod 5, a ≠ b → a ≠ c → b ≠ c →
      (a-b = 1 ∨ a-b = -1) ∨ (a-c = 1 ∨ a-c = -1) ∨ (b-c = 1 ∨ b-c = -1) := by decide

private theorem pentagon_deadline_independence_bound (T : Finset (Fin 1 → ZMod 5))
    (hT : (deadlineGraph 1 0 pentagonChannel).IsIndepSet (T : Set _)) :
    T.card ≤ 2 := by
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
  have eval_ne {s t : Fin 1 → ZMod 5} (ne : s ≠ t) : s 0 ≠ t 0 := by
    intro eq
    apply ne
    funext j
    simpa only [Subsingleton.elim j (0 : Fin 1)] using eq
  have edge {s t : Fin 1 → ZMod 5} (ne : s ≠ t)
      (adj : s 0 - t 0 = 1 ∨ s 0 - t 0 = -1) : (deadlineGraph 1 0 pentagonChannel).Adj s t := by
    obtain ⟨y, hy, hy'⟩ := pentagonChannel_overlap_iff.mpr (Or.inr adj)
    exact ⟨0, by decide, eval_ne ne, fun _ => y,
      fun j => by simpa only [Subsingleton.elim j.val (0 : Fin 1)] using hy,
      fun j => by simpa only [Subsingleton.elim j.val (0 : Fin 1)] using hy'⟩
  rcases pentagon_triple_has_edge (a 0) (b 0) (c 0) (eval_ne hab) (eval_ne hac) (eval_ne hbc)
    with h' | h' | h'
  · exact hT ha hb hab (edge hab h')
  · exact hT ha hc hac (edge hac h')
  · exact hT hb hc hbc (edge hbc h')

/-- A zero-lookahead code on uniform pentagon tapes that uses fewer than
`(5/2)^n` messages has a quantitative whole-block error floor. -/
theorem pentagon_zeroLookahead_finite_bound {n : ℕ} {M : Type*} [Fintype M]
    (enc : (Fin n → ZMod 5) → M) (dec : FiniteSideInformationDecoder n 0 M (ZMod 5) (ZMod 5)) :
    1 - (Fintype.card M : ℝ) * (2/5)^n ≤
      4 * (1 - finiteSideInformationBlockSuccess pentagonSource pentagonChannel_stochastic enc dec) := by
  classical
  have bound := fixedDeadline_success_le_of_word_mass pentagonSource pentagonChannel_stochastic
    (by norm_num : 0 < (1:ℝ)/2) (by norm_num : (1:ℝ)/2 ≤ 1) pentagon_overlap_floor enc dec
    (fun _ : Fin 1 → ZMod 5 => (1:ℝ)/2) (fun _ => by norm_num)
    (fun T hT => by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have le : (T.card : ℝ) ≤ 2 := by exact_mod_cast pentagon_deadline_independence_bound T hT
      linarith)
    (c := (2/5)^n) (by positivity) (A := Set.univ)
    (fun s _ => by
      rw [measureReal_def, tapeLaw, Measure.pi_singleton, ENNReal.toReal_prod]
      simp only [← measureReal_def, pentagonSource_atom, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.div_one, ← mul_pow]
      ring_nf
      exact le_rfl)
  simp only [Set.compl_univ, measureReal_empty, sub_zero, Nat.mod_one, pow_zero, mul_one, pow_one] at bound
  convert bound using 1 <;> ring

/-- Vanishing whole-block error at zero lookahead requires at least
`log₂(5/2)` bits per source symbol. -/
theorem pentagon_zeroLookahead_rate_lower :
    FiniteSideInformationFixedLookaheadRateLowerBound pentagonSource pentagonChannel_stochastic
      0 (Real.logb 2 (5/2)) := by
  intro M _ enc dec R card reliable
  by_contra! hR
  have hr : 2^R < (5:ℝ)/2 := by
    calc
      2^R < (2:ℝ)^(Real.logb 2 (5/2)) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hR
      _ = _ := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hq : 2^R*(2/5) < (1:ℝ) := by linarith
  have qlim : Tendsto (fun n : ℕ => ((2:ℝ)^R*(2/5))^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq
  have negligible : Tendsto (fun n => (Fintype.card (M n) : ℝ)*(2/5)^n) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ qlim
    filter_upwards [card] with n hn
    have eq : (2:ℝ)^((n:ℝ)*R) = ((2:ℝ)^R)^n := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
    rw [mul_pow, ← eq]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  have hl := (tendsto_const_nhds (x := (1:ℝ))).sub negligible
  have hr := ((tendsto_const_nhds (x := (1:ℝ))).sub reliable).const_mul (4:ℝ)
  have impossible := le_of_tendsto_of_tendsto hl hr
    (Eventually.of_forall (fun n => pentagon_zeroLookahead_finite_bound (enc n) (dec n)))
  norm_num at impossible

end SublogLookahead.Systems.Logging.Examples
