module

public import SublogLookahead.Foundations.Divergence.Entropy
public import SublogLookahead.Foundations.Divergence.KL
public import SublogLookahead.Foundations.Probability.Coupling

@[expose] public section

/-! # Chain rules for finite conditional relative entropy

Relative entropy decomposes into a marginal term and conditional row terms.
If the reference row depends only on a coarser history, the row terms also
bound the conditional entropy gained by revealing the extra history.
-/

namespace SublogLookahead.Foundations.Divergence

open Finset Probability

noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- Relative entropy of joint masses splits into the marginal relative entropy
and the expected normalized-row relative entropy. A zero-mass row contributes
zero under the convention for finite real masses. -/
theorem kl_joint_eq_kl_marginal_add_rows (Q P : A → B → ℝ) (K : A → B → ℝ)
    (hq : ∀ a b, 0 ≤ Q a b) (hp : ∀ a b, 0 ≤ P a b)
    (dom : ∀ a b, 0 < Q a b → 0 < P a b)
    (factor : ∀ a b, P a b = (∑ b', P a b') * K a b) :
    kl (Function.uncurry Q) (Function.uncurry P) =
      kl (fun a => ∑ b, Q a b) (fun a => ∑ b, P a b) +
        ∑ a, (∑ b, Q a b) * kl (fun b => Q a b / ∑ b', Q a b') (K a) := by
  let q (a : A) := ∑ b, Q a b
  let p (a : A) := ∑ b, P a b
  have split (a : A) (b : B) :
      Q a b * Real.log (Q a b / P a b) =
        Q a b * Real.log (q a / p a) +
          q a * ((Q a b / q a) * Real.log ((Q a b / q a) / K a b)) := by
    rcases (hq a b).eq_or_lt with hz | hpos
    · simp [← hz]
    have pqpos := dom a b hpos
    have hqa : 0 < q a :=
      hpos.trans_le (single_le_sum (fun j _ => hq a j) (mem_univ b))
    have hpa : 0 < p a :=
      pqpos.trans_le (single_le_sum (fun j _ => hp a j) (mem_univ b))
    have hka : 0 < K a b := by
      rw [factor a b] at pqpos
      exact pos_of_mul_pos_right pqpos hpa.le
    have fraction : Q a b / P a b = (q a / p a) * ((Q a b / q a) / K a b) := by
      rw [factor a b]
      change Q a b / (p a * K a b) = _
      field_simp
    rw [fraction, Real.log_mul (div_pos hqa hpa).ne' (div_pos (div_pos hpos hqa) hka).ne']
    have cancel : q a * (Q a b / q a) = Q a b := by field_simp
    rw [← mul_assoc, cancel]
    ring
  rw [kl, Fintype.sum_prod_type, kl, ← sum_add_distrib]
  simp only [Function.uncurry_apply_pair]
  apply sum_congr rfl
  intro a _
  simp_rw [split, sum_add_distrib, ← sum_mul, ← mul_sum]
  rfl

/-- Expected relative entropy to a reference row equals negative conditional
entropy minus the expected log of the reference row. -/
theorem kl_rows_eq_neg_conditionalEntropy_sub (Q : A → B → ℝ) (K : A → B → ℝ)
    (hq : ∀ a b, 0 ≤ Q a b) (dom : ∀ a b, 0 < Q a b → 0 < K a b) :
    (∑ a, (∑ b, Q a b) * kl (fun b => Q a b / ∑ b', Q a b') (K a)) =
      -conditionalEntropy Q - ∑ a, ∑ b, Q a b * Real.log (K a b) := by
  rw [conditionalEntropy, ← sum_neg_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [kl, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  rcases (hq a b).eq_or_lt with hz | hx
  · simp [← hz]
  let m := ∑ j, Q a j
  have hm : 0 < m := hx.trans_le (single_le_sum (fun j _ => hq a j) (mem_univ b))
  have hk := dom a b hx
  change m * ((Q a b / m) * Real.log ((Q a b / m) / K a b)) =
    -(Q a b * Real.log (m / Q a b)) - Q a b * Real.log (K a b)
  have cancel : m * (Q a b / m) = Q a b := by field_simp
  rw [← mul_assoc, cancel,
    Real.log_div (div_pos hx hm).ne' hk.ne', Real.log_div hx.ne' hm.ne',
    Real.log_div hm.ne' hx.ne']
  ring

/-- A reference row depending only on the coarse history assigns the same
expected log mass before and after forgetting extra history. The drop in
expected row divergence is the gain in conditional entropy. -/
theorem kl_rows_forget_history (Q : A → C → B → ℝ) (K : A → B → ℝ)
    (hq : ∀ a c b, 0 ≤ Q a c b) (dom : ∀ a c b, 0 < Q a c b → 0 < K a b) :
    (∑ r : A × C, (∑ b, Q r.1 r.2 b) *
        kl (fun b => Q r.1 r.2 b / ∑ b', Q r.1 r.2 b') (K r.1)) =
      conditionalEntropy (fun a b => ∑ c, Q a c b) -
        conditionalEntropy (fun (r : A × C) b => Q r.1 r.2 b) +
      ∑ a, (∑ b, ∑ c, Q a c b) * kl (fun b => (∑ c, Q a c b) / ∑ b', ∑ c, Q a c b') (K a) := by
  have cross :
      (∑ r : A × C, ∑ b, Q r.1 r.2 b * Real.log (K r.1 b)) =
        ∑ a, ∑ b, (∑ c, Q a c b) * Real.log (K a b) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    simp_rw [sum_mul]
    rw [sum_comm]
  have hd (a : A) (b : B) (h : 0 < ∑ c, Q a c b) : 0 < K a b := by
    by_contra! hn
    have hz (c : C) : Q a c b = 0 :=
      le_antisymm (le_of_not_gt fun hh => (not_lt_of_ge hn) (dom a c b hh)) (hq a c b)
    simp [hz] at h
  rw [kl_rows_eq_neg_conditionalEntropy_sub (fun (r : A × C) b => Q r.1 r.2 b)
      (fun r b => K r.1 b) (fun r b => hq r.1 r.2 b)
      (fun r b => dom r.1 r.2 b),
    kl_rows_eq_neg_conditionalEntropy_sub (fun a b => ∑ c, Q a c b) K
      (fun a b => sum_nonneg fun c _ => hq a c b) hd,
    cross]
  ring

/-- Expected normalized-row divergence is nonnegative if the reference
assigns at most unit mass at every context with positive weight. -/
theorem kl_rows_nonneg (Q : A → B → ℝ) (K : A → B → ℝ)
    (hq : ∀ a b, 0 ≤ Q a b) (hk : ∀ a b, 0 ≤ K a b)
    (dom : ∀ a b, 0 < Q a b → 0 < K a b)
    (mass : ∀ a, 0 < ∑ b, Q a b → ∑ b, K a b ≤ 1) :
    0 ≤ ∑ a, (∑ b, Q a b) * kl (fun b => Q a b / ∑ b', Q a b') (K a) := by
  apply sum_nonneg
  intro a _
  let m := ∑ b, Q a b
  have hm₀ : 0 ≤ m := sum_nonneg fun b _ => hq a b
  change 0 ≤ m * kl (fun b => Q a b / m) (K a)
  rcases hm₀.eq_or_lt with hz | hm
  · simp [← hz]
  apply mul_nonneg hm.le
  apply kl_nonneg (fun b => div_nonneg (hq a b) hm.le) (hk a)
  · intro b h
    have hz : Q a b = 0 := le_antisymm
      (le_of_not_gt fun hp => (dom a b hp).ne' h) (hq a b)
    simp [hz]
  · rw [← sum_div, show ∑ b, Q a b = m from rfl, div_self hm.ne']
    exact mass a hm

/-- Finite relative entropy cannot increase when keeping only the value of a
deterministic observation. -/
theorem kl_pushMass_le [DecidableEq B] (f : A → B) (Q P : A → ℝ)
    (hq : ∀ a, 0 ≤ Q a) (hp : ∀ a, 0 ≤ P a) (dom : ∀ a, 0 < Q a → 0 < P a) :
    kl (pushMass f Q) (pushMass f P) ≤ kl Q P := by
  let joint (w : A → ℝ) (b : B) (a : A) := if f a = b then w a else 0
  let p := pushMass f P
  let K (b : B) (a : A) := joint P b a / p b
  have jnonneg (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (b : B) (a : A) :
      0 ≤ joint w b a := by simp [joint, apply_ite, hw]
  have jsupport (b : B) (a : A) (h : 0 < joint Q b a) : 0 < joint P b a := by
    by_cases ha : f a = b
    · simpa [joint, ha] using dom a (by simpa [joint, ha] using h)
    · simp [joint, ha] at h
  have pbound (b : B) (a : A) : joint P b a ≤ p b :=
    single_le_sum (fun a _ => jnonneg P hp b a) (mem_univ a)
  have pfactor (b : B) (a : A) : joint P b a = p b * K b a := by
    by_cases hz : p b = 0
    · have zero := le_antisymm ((pbound b a).trans_eq hz) (jnonneg P hp b a)
      simp [hz, zero]
    · dsimp [K]
      field_simp
  have rowNonneg :
      0 ≤ ∑ b, (∑ a, joint Q b a) *
        kl (fun a => joint Q b a / ∑ a', joint Q b a') (K b) := by
    apply kl_rows_nonneg _ _ (jnonneg Q hq)
    · exact fun b a => div_nonneg (jnonneg P hp b a) (pushMass_nonneg f hp b)
    · intro b a h
      have hpos := jsupport b a h
      exact div_pos hpos (hpos.trans_le (pbound b a))
    · intro b h
      obtain ⟨a, -, ha⟩ := (sum_pos_iff_of_nonneg (fun a _ => jnonneg Q hq b a)).mp h
      have hpos := (jsupport b a ha).trans_le (pbound b a)
      unfold K
      rw [← sum_div, show (∑ a, joint P b a) = p b from rfl, div_self hpos.ne']
  calc
    _ ≤ kl (Function.uncurry (joint Q)) (Function.uncurry (joint P)) := by
      rw [kl_joint_eq_kl_marginal_add_rows _ _ K (jnonneg Q hq) (jnonneg P hp) jsupport pfactor]
      exact le_add_of_nonneg_right rowNonneg
    _ = _ := by
      simp only [kl, Fintype.sum_prod_type, Function.uncurry_apply_pair]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      simp [joint, apply_ite, ite_mul]

omit [Fintype B] in
/-- An observation inherits the support inclusion of its two original laws. -/
theorem pushMass_support [DecidableEq B] (f : A → B) {Q P : A → ℝ}
    (hq : ∀ a, 0 ≤ Q a) (hp : ∀ a, 0 ≤ P a) (dom : ∀ a, 0 < Q a → 0 < P a)
    {b : B} (h : 0 < pushMass f Q b) : 0 < pushMass f P b := by
  unfold pushMass at h ⊢
  obtain ⟨a, -, ha⟩ := (sum_pos_iff_of_nonneg (fun a _ => by split <;> simp [hq])).mp h
  by_cases eq : f a = b
  · have hpos := dom a (by simpa [eq] using ha)
    have lower := single_le_sum
      (f := fun a => if f a = b then P a else 0)
      (fun a _ => by split <;> simp [hp]) (mem_univ a)
    simpa [eq] using hpos.trans_le (by simpa [eq] using lower)
  · simp [eq] at ha

omit [Fintype C] in
/-- The pushforward along a bijection reads the mass at its inverse image. -/
theorem pushMass_equiv_apply [DecidableEq C] (e : B ≃ C) (w : B → ℝ) (c : C) :
    pushMass e w c = w (e.symm c) := by
  unfold pushMass
  rw [sum_eq_single (e.symm c)]
  · simp
  · intro b _ h
    have ne : e b ≠ c := fun eq => h (e.eq_symm_apply.mpr eq)
    simp [ne]
  · simp

/-- An invertible relabelling of the observation preserves its relative entropy. -/
theorem kl_pushMass_comp_equiv [DecidableEq B] [DecidableEq C] (f : A → B)
    (e : B ≃ C) (Q P : A → ℝ) :
    kl (pushMass (e ∘ f) Q) (pushMass (e ∘ f) P) = kl (pushMass f Q) (pushMass f P) := by
  rw [← pushMass_comp f e Q, ← pushMass_comp f e P]
  simpa only [kl, pushMass_equiv_apply] using
    (Fintype.sum_equiv e.symm
      (fun c => pushMass f Q (e.symm c) * Real.log (pushMass f Q (e.symm c) / pushMass f P (e.symm c)))
      (fun b => pushMass f Q b * Real.log (pushMass f Q b / pushMass f P b)) fun _ => rfl)

/-- An invertible relabelling of an observation preserves its entropy. -/
theorem entropy_pushMass_comp_equiv [DecidableEq B] [DecidableEq C] (f : A → B)
    (e : B ≃ C) (Q : A → ℝ) :
    entropy (pushMass (e ∘ f) Q) = entropy (pushMass f Q) := by
  rw [← pushMass_comp f e Q]
  have eq : pushMass e (pushMass f Q) = pushMass f Q ∘ e.symm :=
    funext (pushMass_equiv_apply e (pushMass f Q))
  rw [eq]
  exact entropy_comp_equiv e.symm (pushMass f Q)

/-- Conditioning on additional finite history cannot increase conditional
entropy. The two tables have the same joint mass after summing out that
additional history. -/
theorem conditionalEntropy_forget_history (Q : A → C → B → ℝ)
    (hq : ∀ a c b, 0 ≤ Q a c b) :
    conditionalEntropy (fun (r : A × C) b => Q r.1 r.2 b) ≤
      conditionalEntropy (fun a b => ∑ c, Q a c b) := by
  let W (a : A) (b : B) := ∑ c, Q a c b
  let m (a : A) := ∑ b, W a b
  let K (a : A) (b : B) := W a b / m a
  have nonneg (a : A) (b : B) : 0 ≤ W a b := sum_nonneg fun c _ => hq a c b
  have support (a : A) (c : C) (b : B) (hp : 0 < Q a c b) : 0 < W a b :=
    hp.trans_le (single_le_sum (fun c _ => hq a c b) (mem_univ c))
  have row (a : A) (b : B) (h : 0 < W a b) : 0 < m a :=
    h.trans_le (single_le_sum (fun b _ => nonneg a b) (mem_univ b))
  have dom (a : A) (c : C) (b : B) (h : 0 < Q a c b) : 0 < K a b :=
    div_pos (support a c b h) (row a b (support a c b h))
  have pos : 0 ≤ ∑ r : A × C, (∑ b, Q r.1 r.2 b) *
      kl (fun b => Q r.1 r.2 b / ∑ b', Q r.1 r.2 b') (K r.1) := by
    apply kl_rows_nonneg (fun (r : A × C) b => Q r.1 r.2 b) (fun r => K r.1)
      (fun r b => hq r.1 r.2 b)
    · exact fun r b => div_nonneg (nonneg r.1 b) (sum_nonneg fun b _ => nonneg r.1 b)
    · exact fun r b => dom r.1 r.2 b
    · intro r h
      obtain ⟨b, -, hb⟩ := (sum_pos_iff_of_nonneg fun b _ => hq r.1 r.2 b).mp h
      have hm := row r.1 b (support r.1 r.2 b hb)
      unfold K
      rw [← sum_div, show (∑ b, W r.1 b) = m r.1 from rfl, div_self hm.ne']
  have equality := kl_rows_forget_history Q K hq dom
  change _ = conditionalEntropy W - _ + ∑ a, m a * kl (K a) (K a) at equality
  simp only [kl_self, mul_zero, sum_const_zero, add_zero] at equality
  rw [equality] at pos
  exact sub_nonneg.mp pos

/-- The entropy of a conditional finite probability table is at most the
logarithm of the number of outcomes in a row. -/
theorem conditionalEntropy_le_log_card [Nonempty B] (Q : A → B → ℝ)
    (hq : ∀ a b, 0 ≤ Q a b) (total : ∑ a, ∑ b, Q a b = 1) :
    conditionalEntropy Q ≤ Real.log (Fintype.card B) := by
  let size : ℝ := Fintype.card B
  have hsize : 0 < size := by dsimp [size]; exact_mod_cast Fintype.card_pos
  let K (_ : A) (_ : B) := size⁻¹
  have rowSum (a : A) : ∑ b, K a b = 1 := by
    simp only [K, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hsize.ne'
  have nonneg := kl_rows_nonneg Q K hq (fun _ _ => (inv_pos.mpr hsize).le)
    (fun _ _ _ => inv_pos.mpr hsize) (fun a _ => (rowSum a).le)
  rw [kl_rows_eq_neg_conditionalEntropy_sub Q K hq (fun _ _ _ => inv_pos.mpr hsize)] at nonneg
  have cross : (∑ a, ∑ b, Q a b * Real.log (K a b)) = -Real.log size := by
    simp only [K, ← sum_mul]
    rw [total, one_mul, Real.log_inv]
  rw [cross] at nonneg
  change _ ≤ Real.log size
  linarith


end

end SublogLookahead.Foundations.Divergence
