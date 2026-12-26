module

public import SublogLookahead.InformationTheory.GraphEntropy.OverlapDecodingStatement

@[expose] public section

/-! Finite mixtures with overlapping output rows for distinct target labels. -/

namespace SublogLookahead.InformationTheory.GraphEntropy

open Foundations.Divergence Foundations.Probability Finset

variable {Y Z : Type*} [Fintype Y] [DecidableEq Z]

/-- Common row mass is covered by the error of the first row and the probability
of the correct answer under the second row. -/
theorem massOverlap_le_error_add_answer_mass (p q : Y → ℝ) (decode : Y → Z) (a : Z) :
    massOverlap p q ≤ eventMass p {y | decode y ≠ a} + pushMass decode q a := by
  classical
  rw [massOverlap, eventMass_def, pushMass, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases heq : decode y = a <;> simp [heq]

private theorem error_add_answer_mass (p : Y → ℝ) (decode : Y → Z) (a : Z) :
    eventMass p {y | decode y ≠ a} + pushMass decode p a = ∑ y, p y := by
  classical
  rw [eventMass_def, pushMass, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by by_cases h : decode y = a <;> simp [h]

theorem overlap_le_mean_decoding_error : OverlapDecodingError := by
  intro S Y Z _ _ _ _ _ w hw K hK target decode ζ overlap
  classical
  let π := pushMass target w
  have hπ : IsProbVec π :=
    ⟨pushMass_nonneg target hw.nonneg, (pushMass_sum target w).trans hw.sum_eq_one⟩
  obtain ⟨a, _, mode⟩ := univ.exists_mem_eq_sup' univ_nonempty π
  have modal (b : Z) : π b ≤ π a := mode ▸ le_sup' (s := univ) π (mem_univ b)
  obtain ⟨b, hb⟩ := hπ.exists_pos
  have ha : 0 < π a := hb.trans_le (modal b)
  let active := univ.filter fun t : S => target t = a ∧ 0 < w t
  have inhabited : active.Nonempty := by
    by_contra empty
    apply ha.not_ge
    apply sum_nonpos
    intro s _
    by_cases hs : target s = a
    · have h : ¬ 0 < w s := fun hp => empty ⟨s, mem_filter.mpr ⟨mem_univ _, hs, hp⟩⟩
      simpa [hs] using le_of_not_gt h
    · simp [hs]
  let loss (s : S) := eventMass (K s) {y | decode y ≠ target s}
  obtain ⟨t, ht, least⟩ := active.exists_min_image loss inhabited
  obtain ⟨ta, wt⟩ := (mem_filter.mp ht).2
  let R := pushMass decode (K t)
  let atom (b : Z) : ℝ := if b = a then 1 else 0
  let f (b : Z) := R b - atom b
  have Rsum : ∑ b, R b = 1 := (pushMass_sum decode (K t)).trans (hK t wt).sum_eq_one
  have sumf : ∑ b, f b = 0 := by simp [f, atom, sum_sub_distrib, Rsum]
  have nonpos : ∑ b, π b * f b ≤ 0 := calc
    ∑ b, π b * f b ≤ ∑ b, π a * f b := by
      apply sum_le_sum
      intro b _
      by_cases heq : b = a
      · simp [heq]
      · exact mul_le_mul_of_nonneg_right (modal b)
          (by simpa [f, atom, heq, R] using pushMass_nonneg decode (hK t wt).nonneg b)
    _ = 0 := by rw [← mul_sum, sumf, mul_zero]
  have missing : ∑ s, w s * (1 - atom (target s)) = 1 - π a := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hw.sum_eq_one]
    rw [← pushMass_integral target w atom]
    simp [atom, π, mul_ite]
  have diag : loss t + R a = 1 := by
    simpa [loss, R, ta] using (error_add_answer_mass (K t) decode a).trans (hK t wt).sum_eq_one
  have per (s : S) : w s * (ζ * (1 - atom (target s)) - loss s) ≤ w s * f (target s) := by
    rcases (hw.nonneg s).eq_or_lt with zero | hs
    · simp [← zero]
    apply mul_le_mul_of_nonneg_left _ hs.le
    by_cases eq : target s = a
    · have ltLoss := least s (mem_filter.mpr ⟨mem_univ _, eq, hs⟩)
      simp only [eq, atom, ite_true, sub_self, mul_zero, zero_sub, f]
      linarith
    · have covered := (overlap s t hs wt (ta ▸ eq)).trans
          (massOverlap_le_error_add_answer_mass (K s) (K t) decode (target s))
      change ζ * (1 - atom (target s)) - loss s ≤ R (target s) - atom (target s)
      simp only [atom, eq, ite_false, sub_zero, mul_one]
      change ζ ≤ loss s + R (target s) at covered
      linarith
  have bound := (sum_le_sum (fun s (_ : s ∈ univ) => per s)).trans
    ((pushMass_integral target w f).symm.le.trans nonpos)
  have expand (s : S) : w s * (ζ * (1 - atom (target s)) - loss s) =
      ζ * (w s * (1 - atom (target s))) - w s * loss s := by ring
  simp only [expand, sum_sub_distrib, ← mul_sum, missing] at bound
  change ζ * (1 - univ.sup' univ_nonempty π) ≤ ∑ s, w s * loss s
  rw [mode]
  linarith

/-- A changed probability law supported on an event costs at least the negative
logarithm of the original event mass in KL. The event has positive mass under
the original law whenever the change is absolutely continuous. -/
theorem success_event_log_le_kl {p q : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hq : IsProbVec q)
    (E : Set Y) (ac : ∀ y, p y = 0 → q y = 0) (correct : ∀ y ∉ E, q y = 0) :
    0 < eventMass p E ∧ -Real.log (eventMass p E) ≤ kl q p := by
  classical
  obtain ⟨i, hi⟩ := hq.exists_pos
  have hiE : i ∈ E := by_contra fun h => hi.ne' (correct i h)
  have pi : 0 < p i := lt_of_le_of_ne (hp i) (fun h => hi.ne' (ac i h.symm))
  let m := eventMass p E
  have hm : 0 < m := by
    rw [show m = ∑ y, if y ∈ E then p y else 0 from eventMass_def p E]
    exact (show 0 < (if i ∈ E then p i else 0) by simpa [hiE] using pi).trans_le
      (single_le_sum (f := fun y => if y ∈ E then p y else 0)
        (fun y _ => by split <;> simp [hp]) (mem_univ i))
  refine ⟨hm, ?_⟩
  let r (y : Y) := (if y ∈ E then p y else 0) / m
  have hr : IsProbVec r := by
    refine ⟨fun y => div_nonneg (by split <;> simp [hp]) hm.le, ?_⟩
    change (∑ y, (if y ∈ E then p y else 0) / m) = 1
    rw [← sum_div, ← eventMass_def]
    exact div_self hm.ne'
  have hqr (y : Y) (h : r y = 0) : q y = 0 := by
    by_cases hy : y ∈ E
    · exact ac y (by simpa [r, hy, hm.ne'] using h)
    · exact correct y hy
  have KL : kl q r = kl q p + Real.log m := by
    unfold kl
    calc
      _ = ∑ y, (q y * Real.log (q y / p y) + q y * Real.log m) := by
        apply sum_congr rfl
        intro y _
        by_cases hq0 : q y = 0
        · simp [hq0]
        have hy : y ∈ E := by_contra fun h => hq0 (correct y h)
        have hp0 : p y ≠ 0 := fun h => hq0 (ac y h)
        rw [show r y = p y / m by simp [r, hy], div_div_eq_mul_div,
          ← div_mul_eq_mul_div, Real.log_mul (div_ne_zero hq0 hp0) hm.ne', mul_add]
      _ = _ := by rw [sum_add_distrib, ← sum_mul, hq.sum_eq_one, one_mul]
  have h := kl_nonneg hq.nonneg hr.nonneg hqr (by rw [hr.sum_eq_one, hq.sum_eq_one])
  linarith

/-- A law supported on a success event incurs at least the reference failure
probability in KL. The reference may vanish at atoms of zero changed mass. -/
theorem failure_mass_le_kl_of_success {p q : Y → ℝ} (hp : IsProbVec p) (hq : IsProbVec q)
    (E : Set Y) (ac : ∀ y, p y = 0 → q y = 0) (correct : ∀ y ∈ E, q y = 0) :
    eventMass p E ≤ kl q p := by
  obtain ⟨hm, bound⟩ := success_event_log_le_kl hp.nonneg hq Eᶜ ac
    (fun y hy => correct y (by simpa using hy))
  have split := (eventMass_add_compl p E).trans hp.sum_eq_one
  linarith [Real.log_le_sub_one_of_pos hm]

/-- The sharp form of `failure_mass_le_kl_of_success`: if `q` puts no mass on the failure
event `E`, then `-log (1 - p(E)) ≤ kl q p`. Since `x ≤ -log (1 - x)`, this is stronger, and it
is the binary relative entropy `kl(Bernoulli 0, Bernoulli p(E))` of the event. -/
theorem neg_log_one_sub_failure_mass_le_kl {p q : Y → ℝ} (hp : IsProbVec p) (hq : IsProbVec q)
    (E : Set Y) (ac : ∀ y, p y = 0 → q y = 0) (correct : ∀ y ∈ E, q y = 0) :
    eventMass p E < 1 ∧ -Real.log (1 - eventMass p E) ≤ kl q p := by
  obtain ⟨hm, bound⟩ := success_event_log_le_kl hp.nonneg hq Eᶜ ac
    (fun y hy => correct y (by simpa using hy))
  have split := (eventMass_add_compl p E).trans hp.sum_eq_one
  have hc : eventMass p Eᶜ = 1 - eventMass p E := by linarith
  rw [hc] at hm bound
  exact ⟨by linarith, bound⟩

theorem overlap_le_mean_success_kl : OverlapSuccessKL := by
  intro S Y Z _ _ _ _ _ w hw K Q hK hQ target decode ζ overlap ac correct
  apply (overlap_le_mean_decoding_error hw hK target decode overlap).trans
  apply sum_le_sum
  intro s _
  rcases (hw.nonneg s).eq_or_lt with zero | hs
  · simp [← zero]
  exact mul_le_mul_of_nonneg_left
    (failure_mass_le_kl_of_success (hK s hs) (hQ s hs) _ (ac s hs) (correct s hs)) hs.le

end SublogLookahead.InformationTheory.GraphEntropy
