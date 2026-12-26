module

public import SublogLookahead.Foundations.Probability.MassOverlap
public import SublogLookahead.InformationTheory.GraphEntropy.OverlapDecoding
public import SublogLookahead.InformationTheory.GraphEntropy.SuccessPackingStatement

@[expose] public section

/-! # Typical independent-set entropy under successful decoding

The entropy estimate for a list and its exceptional mass is a relaxed list-decoding Fano
inequality. For sharp finite-alphabet forms, see Y. Sakai, *Generalizations of Fano's
Inequality for Conditional Information Measures via Majorization Theory*, Entropy 22 (2020),
288, https://doi.org/10.3390/e22030288. The graph determines the list through the reference
row errors, and conditioning on success bounds its exceptional mass in terms of row KL.
-/

namespace SublogLookahead.InformationTheory.GraphEntropy

open Foundations.Divergence Foundations.Probability Finset Real

noncomputable section

variable {Z Y : Type*} [Fintype Z] [Fintype Y]

/-- A finite distribution with all but a given mass on at most `A` outcomes has entropy at
most a binary class label, the log of `A`, and the exceptional mass times the full log size. -/
theorem entropy_le_log_card_of_exception {w : Z → ℝ} (hw : IsProbVec w)
    (s : Finset Z) {A : ℕ} (hA : 1 ≤ A) (hs : s.card ≤ A) :
    entropy w ≤ log 2 + log A + log (Fintype.card Z) * eventMass w (s : Set Z)ᶜ := by
  classical
  obtain ⟨z, hz⟩ := hw.exists_pos
  let _ : Nonempty Z := ⟨z⟩
  let N : ℝ := Fintype.card Z
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos (α := Z))
  have hA' : 0 < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  let v (i : Z) := if i ∈ s then 1 / (2 * (A : ℝ)) else 1 / (2*N)
  have hv (i : Z) : 0 < v i := by dsimp [v]; split <;> positivity
  have mass : ∑ i, v i ≤ 1 := by
    rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ s)]
    rw [show univ.filter (fun i => i ∈ s) = s by ext i; simp]
    have good : ∑ i ∈ s, v i = (s.card : ℝ) / (2 * A) := by
      calc
        _ = ∑ _i ∈ s, (1 / (2*(A:ℝ))) := sum_congr rfl (fun i hi => by simp [v,hi])
        _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]
    have bad : (∑ i ∈ univ.filter (fun i => i ∉ s), v i) ≤ N / (2*N) := by
      calc
        _ = ∑ _i ∈ univ.filter (fun i => i ∉ s), (1 / (2*N)) :=
          sum_congr rfl (fun i hi => by simp [v,(mem_filter.mp hi).2])
        _ = ((univ.filter (fun i => i ∉ s)).card : ℝ) / (2*N) := by
          simp [nsmul_eq_mul, div_eq_mul_inv]
        _ ≤ _ := div_le_div_of_nonneg_right (by dsimp [N]; exact_mod_cast (card_le_univ _)) (by positivity)
    have good' : (s.card : ℝ) / (2*(A:ℝ)) ≤ (A:ℝ) / (2*A) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hs) (by positivity)
    rw [good]
    apply (add_le_add good' bad).trans
    field_simp
    linarith
  have nonneg := kl_nonneg hw.nonneg (fun i => (hv i).le)
    (fun i h => ((hv i).ne' h).elim) (mass.trans_eq hw.sum_eq_one.symm)
  let bad (i : Z) := if i ∈ s then 0 else w i
  have badSum : (∑ i, bad i) = eventMass w (s : Set Z)ᶜ := by
    rw [eventMass_def]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ s <;> simp [bad,hi]
  have point (i : Z) :
      w i * log (w i / v i) ≤ w i * log (w i) + w i * (log 2 + log A) + log N * bad i := by
    by_cases zero : w i = 0
    · simp [zero,bad]
    rw [log_div zero (hv i).ne']
    by_cases hi : i ∈ s
    · have logv : log (v i) = -(log 2 + log A) := by
        rw [show v i = 1 / (2 * A) by simp [v, hi], one_div, log_inv,
          log_mul (by norm_num : (2:ℝ) ≠ 0) hA'.ne']
      rw [logv]
      simp only [bad, ite_eq_left hi, mul_zero, add_zero]
      linarith
    · have logv : log (v i) = -(log 2 + log N) := by
        rw [show v i = 1 / (2 * N) by simp [v, hi], one_div, log_inv,
          log_mul (by norm_num : (2:ℝ) ≠ 0) hN.ne']
      have add0 := mul_nonneg (hw.nonneg i) (log_nonneg (show 1 ≤ (A:ℝ) by exact_mod_cast hA))
      rw [logv]
      simp only [bad, ite_eq_right hi]
      linarith
  have bounded := (sum_le_sum (fun i (_ : i ∈ univ) => point i))
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hw.sum_eq_one, one_mul, badSum] at bounded
  rw [entropy_eq_neg_sum]
  unfold kl at nonneg
  linarith

/-- A successful change of output law bounds the posterior mass of rows whose original
decoding error reaches half the overlap threshold. -/
theorem high_error_mass_le_mean_kl {w : Z → ℝ} (hw : IsProbVec w) {K Q : Z → Y → ℝ}
    (hK : ∀ z, 0 < w z → IsProbVec (K z)) (hQ : ∀ z, 0 < w z → IsProbVec (Q z))
    (decode : Y → Z) {η : ℝ} (hη : 0 < η)
    (ac : ∀ z, 0 < w z → ∀ y, K z y = 0 → Q z y = 0)
    (correct : ∀ z, 0 < w z → ∀ y, decode y ≠ z → Q z y = 0) :
    eventMass w {z | η/2 ≤ eventMass (K z) {y | decode y ≠ z}} ≤
      2 * (∑ z, w z * kl (Q z) (K z)) / η := by
  classical
  rw [le_div_iff₀ hη, eventMass_def, sum_mul, mul_sum]
  apply sum_le_sum
  intro z _
  rcases (hw.nonneg z).eq_or_lt with h | hz
  · simp [← h]
  have cost := failure_mass_le_kl_of_success (hK z hz) (hQ z hz)
    {y | decode y ≠ z} (ac z hz) (correct z hz)
  have pos := eventMass_nonneg (hK z hz).nonneg {y | decode y ≠ z}
  simp only [Set.mem_ofPred_eq]
  split_ifs with high
  · calc
      w z * η ≤ w z * (2 * kl (Q z) (K z)) := mul_le_mul_of_nonneg_left (by linarith) hz.le
      _ = _ := by ring
  · simp only [zero_mul]
    exact mul_nonneg (by norm_num) (mul_nonneg hz.le (pos.trans cost))

theorem success_packing_entropy : SuccessPackingEntropy := by
  intro Z Y _ _ w hw K Q hK hQ G decode T A hA pack η hη adjacent ac correct
  classical
  let loss (z : Z) := eventMass (K z) {y | decode y ≠ z}
  let s := univ.filter (fun z => z ∈ T ∧ 0 < w z ∧ loss z < η/2)
  have mem (z : Z) : z ∈ s ↔ z ∈ T ∧ 0 < w z ∧ loss z < η/2 := by simp [s]
  have indep : G.IsIndepSet (s : Set Z) := by
    intro z hz t ht hzt hadj
    obtain ⟨_, hp, hl⟩ := (mem z).1 hz
    obtain ⟨_, hp', hl'⟩ := (mem t).1 ht
    have overlap := (adjacent z t hp hp' hadj).trans
      (massOverlap_le_sum_errors (hK t hp').nonneg hzt decode)
    change η ≤ loss z + loss t at overlap
    linarith
  have hcard := pack s (fun z hz => ((mem z).1 hz).1) indep
  have exceptional : eventMass w (s : Set Z)ᶜ ≤ eventMass w Tᶜ + eventMass w {z | η/2 ≤ loss z} := by
    rw [eventMass_def, eventMass_def, eventMass_def, ← sum_add_distrib]
    apply sum_le_sum
    intro z _
    rcases (hw.nonneg z).eq_or_lt with h | hz
    · simp [← h]
    by_cases ht : z ∈ T
    · by_cases hl : loss z < η/2
      · have hs := (mem z).2 ⟨ht, hz, hl⟩
        simp [ht, hs, not_le.mpr hl]
      · have hs : z ∉ s := fun h => hl ((mem z).1 h).2.2
        simp [ht, hs, le_of_not_gt hl]
    · have hs : z ∉ s := fun h => ht ((mem z).1 h).1
      by_cases hl : η/2 ≤ loss z <;> simp [hs, ht, hl, hw.nonneg]
  calc
    _ ≤ _ := entropy_le_log_card_of_exception hw s hA hcard
    _ ≤ _ := by
      obtain ⟨z, _⟩ := hw.exists_pos
      let _ : Nonempty Z := ⟨z⟩
      have card₁ : 1 ≤ (Fintype.card Z : ℝ) := by
        exact_mod_cast (show 1 ≤ Fintype.card Z from Fintype.card_pos)
      have bad := high_error_mass_le_mean_kl hw hK hQ decode hη ac correct
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (exceptional.trans (add_le_add le_rfl bad)) (log_nonneg card₁))

/-- Averaging one-block packing bounds over contexts gives the conditional entropy of the
actual joint table. Zero-mass contexts require no probability or decoder assumption. -/
theorem conditional_entropy_le_mean_packing {C : Type*} [Fintype C] {m : C → ℝ}
    (hm : IsProbVec m) {w : C → Z → ℝ} (hw : ∀ c, 0 < m c → IsProbVec (w c))
    (atyp cost : C → ℝ) (L B η : ℝ)
    (bound : ∀ c, 0 < m c → entropy (w c) ≤ L + B * (atyp c + 2 * cost c / η)) :
    conditionalEntropy (fun c z => m c * w c z) ≤
      L + B * ((∑ c, m c * atyp c) + 2 * (∑ c, m c * cost c) / η) := by
  have joint (c : C) (z : Z) : 0 ≤ m c * w c z := by
    rcases (hm.nonneg c).eq_or_lt with h | h
    · simp [← h]
    · exact mul_nonneg h.le ((hw c h).nonneg z)
  rw [conditionalEntropy_eq_sum_entropy joint]
  calc
    _ ≤ ∑ c, m c * (L + B * (atyp c + 2 * cost c / η)) := by
      apply sum_le_sum
      intro c _
      rcases (hm.nonneg c).eq_or_lt with h | h
      · simp [← h]
      · rw [← mul_sum, (hw c h).sum_eq_one, mul_one]
        simp only [mul_div_cancel_left₀ _ h.ne']
        exact mul_le_mul_of_nonneg_left (bound c h) h.le
    _ = _ := by
      have expand (c : C) :
          m c * (L + B * (atyp c + 2 * cost c / η)) =
          m c * L + B * (m c * atyp c) + B * (2 / η) * (m c * cost c) := by ring
      simp only [expand, sum_add_distrib, ← sum_mul, ← mul_sum, hm.sum_eq_one, one_mul]
      ring

end
end SublogLookahead.InformationTheory.GraphEntropy
