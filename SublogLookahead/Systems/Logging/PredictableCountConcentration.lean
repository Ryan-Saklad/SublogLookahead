module

public import SublogLookahead.Systems.Logging.PredictableCountConcentrationStatement

@[expose] public section

/-! # A finite second-moment tail for predictable counts

The current history makes every earlier centered event indicator constant on
each fiber. Centering on that fiber removes every off-diagonal term of the
second moment.
-/

namespace SublogLookahead.Systems.Logging

open Finset
open SublogLookahead.Foundations.Probability (eventMass eventMass_def eventMass_eq_sum_filter)
open scoped Classical

/-- A finite observed-history Chebyshev bound for the excess of the event
count over its cumulative conditional risk. -/
theorem predictableCountConcentration : PredictableCountConcentration := by
  intro Ω _ Obs n p hp observe refines occurs risk adapted predictable bounds cond z hz
  let d (i : Fin n) (u : Ω) := (if occurs i u then (1 : ℝ) else 0) - risk i u
  have center (i : Fin n) (u : Ω) :
      eventMass (fun v => p v * d i v) {v | observe i.val v = observe i.val u} = 0 := by
    have identity :
        eventMass (fun v => p v * d i v) {v | observe i.val v = observe i.val u} =
          eventMass p {v | observe i.val v = observe i.val u ∧ occurs i v} -
            risk i u * eventMass p {v | observe i.val v = observe i.val u} := by
      rw [eventMass_def, eventMass_def, eventMass_def, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      by_cases hv : observe i.val v = observe i.val u
      · by_cases h : occurs i v <;> simp [d, hv, h, predictable i v u hv] <;> ring
      · simp [hv]
    rw [identity, cond, sub_self]
  have forward (i j : Fin n) (hij : i < j) : (∑ u, p u * (d i u * d j u)) = 0 := by
    let history := observe j.val
    let live := (univ : Finset Ω).image history
    have maps (u : Ω) (_ : u ∈ (univ : Finset Ω)) : history u ∈ live :=
      mem_image_of_mem history (mem_univ u)
    rw [← sum_fiberwise_of_maps_to maps]
    refine sum_eq_zero fun h hh => ?_
    obtain ⟨u, _, rfl⟩ := mem_image.mp hh
    have past (v : Ω) (hv : history v = history u) : d i v = d i u := by
      have step : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hij
      dsimp only [d]
      rw [adapted i v u (refines step hv), predictable i v u (refines (Nat.le_of_lt hij) hv)]
    calc
      _ = d i u * eventMass (fun v => p v * d j v) {v | observe j.val v = observe j.val u} := by
        rw [eventMass_eq_sum_filter, mul_sum]
        refine sum_congr rfl fun v hv => ?_
        rw [past v (mem_filter.mp hv).2]
        ring
      _ = 0 := by rw [center, mul_zero]
  have cross (i j : Fin n) (hij : i ≠ j) : (∑ u, p u * (d i u * d j u)) = 0 := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact forward i j h
    · calc
        _ = ∑ u, p u * (d j u * d i u) := sum_congr rfl fun u _ => by rw [mul_comm (d i u)]
        _ = 0 := forward j i h
  have energy :
      (∑ u, p u * (∑ i, d i u)^2) = ∑ i, ∑ u, p u * (d i u)^2 := by
    calc
      _ = ∑ u, ∑ i, ∑ j, p u * (d i u * d j u) := by simp_rw [pow_two, sum_mul, mul_sum]
      _ = ∑ i, ∑ j, ∑ u, p u * (d i u * d j u) := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_eq_single i (fun j _ hj => cross i j (Ne.symm hj)) (by simp)]
        simp only [pow_two]
  have diag (i : Fin n) : (∑ u, p u * (d i u)^2) ≤ 1 := by
    rw [← hp.sum_eq_one]
    refine sum_le_sum fun u _ => ?_
    have sq : (d i u)^2 ≤ 1 := by
      have ⟨lo, hi⟩ := bounds i u
      have hd : |d i u| ≤ 1 := by
        apply abs_le.mpr
        unfold d
        split <;> constructor <;> linarith
      simpa using (sq_le_sq.mpr (show |d i u| ≤ |(1 : ℝ)| by simpa using hd))
    simpa using mul_le_mul_of_nonneg_left sq (hp.nonneg u)
  have count (u : Ω) : (∑ i, d i u) =
      ((univ.filter fun i => occurs i u).card : ℝ) - ∑ i, risk i u := by
    simp only [d, sum_sub_distrib]
    rw [sum_boole]
  simp_rw [← count]
  apply (le_div_iff₀ (pow_pos hz _)).mpr
  rw [eventMass_def, sum_mul]
  calc
    _ ≤ ∑ u, p u * (∑ i, d i u)^2 := by
      refine sum_le_sum fun u _ => ?_
      by_cases h : z ≤ ∑ i, d i u
      · simp only [Set.mem_ofPred_eq, h, ite_true]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le h _) (hp.nonneg u)
      · simp only [Set.mem_ofPred_eq, h, ite_false, zero_mul]
        exact mul_nonneg (hp.nonneg u) (sq_nonneg _)
    _ = ∑ i, ∑ u, p u * (d i u)^2 := energy
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ => diag i
    _ = n := by simp

end SublogLookahead.Systems.Logging
