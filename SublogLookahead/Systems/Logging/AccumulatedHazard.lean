module

public import SublogLookahead.Systems.Logging.AccumulatedHazardStatement

@[expose] public section

/-! Exponential survival bounds for history-dependent test hazards. -/

namespace SublogLookahead.Systems.Logging

open Foundations.Probability Finset
open scoped Classical

private theorem step_le {Ω O : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : ∀ u, 0 ≤ p u)
    (obs : Ω → O) (pass : Ω → Prop) (charge W : Ω → ℝ) (hW : ∀ u, 0 ≤ W u)
    (cPast : ∀ u v, obs u = obs v → charge u = charge v)
    (wPast : ∀ u v, obs u = obs v → W u = W v)
    (bound : ∀ u, eventMass p {v | obs v = obs u ∧ pass v} ≤
      (1 - charge u) * eventMass p {v | obs v = obs u}) :
    ∑ u, p u * ((if pass u then Real.exp (charge u) else 0) * W u) ≤ ∑ u, p u * W u := by
  let histories := (univ : Finset Ω).image obs
  have maps (u : Ω) (_ : u ∈ univ) : obs u ∈ histories := mem_image_of_mem _ (mem_univ _)
  rw [← sum_fiberwise_of_maps_to maps, ← sum_fiberwise_of_maps_to maps (fun u => p u * W u)]
  apply sum_le_sum
  intro o ho
  obtain ⟨x, _, rfl⟩ := mem_image.mp ho
  let full := eventMass p {v | obs v = obs x}
  let live := eventMass p {v | obs v = obs x ∧ pass v}
  have left : (∑ u ∈ univ.filter (fun u => obs u = obs x),
      p u * ((if pass u then Real.exp (charge u) else 0) * W u)) =
      (W x * Real.exp (charge x)) * live := by
    rw [show live = _ from eventMass_def p _, mul_sum, sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases heq : obs u = obs x
    · by_cases h : pass u <;> simp [heq, h, wPast u x heq, cPast u x heq]
      ring
    · simp [heq]
  have right : (∑ u ∈ univ.filter (fun u => obs u = obs x), p u * W u) = W x * full := by
    rw [show full = _ from eventMass_def p _, mul_sum, sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases heq : obs u = obs x <;> simp [heq, wPast u x, mul_comm]
  have full₀ : 0 ≤ full := eventMass_nonneg hp _
  have hscalar : 1 - charge x ≤ Real.exp (-(charge x)) := by linarith [Real.add_one_le_exp (-(charge x))]
  have tilted : live ≤ Real.exp (-(charge x)) * full :=
    (bound x).trans (mul_le_mul_of_nonneg_right hscalar full₀)
  rw [left, right]
  calc
    _ ≤ (W x * Real.exp (charge x)) * (Real.exp (-(charge x)) * full) :=
      mul_le_mul_of_nonneg_left tilted (mul_nonneg (hW x) (Real.exp_pos _).le)
    _ = _ := by rw [Real.exp_neg]; field_simp

theorem accumulated_hazard_survival : AccumulatedHazardBound := by
  intro Ω _ Obs n p hp observe refines pass charge passPast chargePast bound
  let factor (i : Fin n) (u : Ω) := if pass i u then Real.exp (charge i u) else 0
  let prior (k : ℕ) := univ.filter (fun i : Fin n => i.val < k)
  let score (k : ℕ) (u : Ω) := ∏ i ∈ prior k, factor i u
  have step (k : ℕ) (hk : k < n) : (∑ u, p u * score (k+1) u) ≤ ∑ u, p u * score k u := by
    let i : Fin n := ⟨k, hk⟩
    have past (u v : Ω) (same : observe k u = observe k v) : score k u = score k v := by
      apply prod_congr rfl
      intro j hj
      have earlier : j.val < k := (mem_filter.mp hj).2
      simp only [factor, passPast j u v (refines (by omega) same),
        chargePast j u v (refines earlier.le same)]
    have next : prior (k+1) = insert i (prior k) := by
      ext j
      simp only [prior, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      change (j.val < k + 1) ↔ j.val = k ∨ j.val < k
      omega
    have fresh : i ∉ prior k := by simp [prior, i]
    have unfoldNext (u : Ω) : score (k+1) u = factor i u * score k u := by
      simp only [score, next, prod_insert fresh]
    simp only [unfoldNext]
    exact step_le hp.nonneg (observe k) (pass i) (charge i) (score k)
      (fun u => prod_nonneg fun j _ => by dsimp [factor]; split <;> positivity)
      (chargePast i) past (bound i)
  have invariant (k : ℕ) (hk : k ≤ n) : ∑ u, p u * score k u ≤ 1 := by
    induction k with
    | zero => simp [score, prior, hp.sum_eq_one]
    | succ k ih => exact (step k (by omega)).trans (ih (by omega))
  have all : prior n = univ := by ext i; simp [prior]
  have last (u : Ω) : score n u = if ∀ i, pass i u then Real.exp (∑ i, charge i u) else 0 := by
    simp only [score, all, factor, Fintype.prod_ite_zero, Real.exp_sum]
    by_cases alive : ∀ i, pass i u <;> simp [alive]
  have moment := invariant n le_rfl
  simp_rw [last] at moment
  refine ⟨moment, fun t => ?_⟩
  have point (u : Ω) : (if (∀ i, pass i u) ∧ t ≤ ∑ i, charge i u then p u else 0) *
       Real.exp t ≤ p u * (if ∀ i, pass i u then Real.exp (∑ i, charge i u) else 0) := by
    by_cases alive : ∀ i, pass i u
    · by_cases high : t ≤ ∑ i, charge i u
      · simpa [alive, high] using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr high) (hp.nonneg u)
      · simpa [alive, high] using mul_nonneg (hp.nonneg u) (Real.exp_pos (∑ i, charge i u)).le
    · simp [alive]
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _), eventMass_def, sum_mul]
  exact (sum_le_sum (fun u _ => point u)).trans moment

end SublogLookahead.Systems.Logging
