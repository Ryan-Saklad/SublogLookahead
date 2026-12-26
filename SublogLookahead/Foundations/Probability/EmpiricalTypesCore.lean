module

public import SublogLookahead.Foundations.Decision.Expectation
public import SublogLookahead.Foundations.Divergence.KL
public import SublogLookahead.Foundations.Probability.Product
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

/-! # The method of types for iid words over a finite alphabet

A word is a map `w : I → V` from a finite index set to a finite alphabet.
`symbolCount w a` counts the positions carrying `a`, `typeClass w` is the set of
words with the same counts as `w`, and `empiricalLaw w a = symbolCount w a / |I|`
is its type. Two words have the same type exactly when they differ by a
permutation of positions (`mem_typeClass_iff_exists_perm`).

Under iid draws from `p` (the product `tensor fun _ => p`):

* the mass of a word is `∏ₐ p aᶜᵒᵘⁿᵗ` (`tensor_const_eq_prod_pow`), and a type
  class has `Nat.multinomial` times that mass (`eventMass_typeClass`), with no
  condition on `p`;
* the type class of `w` has mass `exp(-n KL(q ‖ p))` times its mass under the
  type `q` of `w` itself (`eventMass_typeClass_eq_exp_mul`), whenever `p` is
  positive on the symbols that `w` uses;
* `exp(-n KL(q ‖ p)) / (n + 1)^|V| ≤ P(type class of w) ≤ exp(-n KL(q ‖ p))`
  (`eventMass_typeClass_le_exp_kl`, `exp_kl_div_le_eventMass_typeClass`); the
  upper bound needs only `p ≥ 0`;
* any event `E` all of whose words have type at KL distance at least `D` from
  `p` has mass at most `(n + 1)^|V| exp(-n D)` (`eventMass_le_of_kl_ge`, the
  finite-sample Sanov bound), and an event containing a type class has at least
  that class's mass.

On an ordered alphabet `Fin N`, the empirical distribution function of `n` iid
draws is uniformly within `ε` of the true one except on mass
`2 (N - 1) exp(-2 n ε²)` (`eventMass_exists_cumulative_sub_ge_le`): Hoeffding at
each of the `N - 1` interior cuts and a union bound. -/


namespace SublogLookahead.Foundations.Probability

open Finset SublogLookahead.Foundations.Divergence
open SublogLookahead.Foundations.Decision (expectation)

noncomputable section

variable {I V : Type*}

/-- The number of positions of the word `w` that carry the symbol `a`. -/
def symbolCount (w : I → V) (a : V) : ℕ := Nat.card {i // w i = a}

/-- The type class of `w`: the words with the same count of every symbol. -/
def typeClass (w : I → V) : Set (I → V) := {z | ∀ a, symbolCount z a = symbolCount w a}

/-- The type of `w`: the relative frequency of each symbol. -/
def empiricalLaw [Fintype I] (w : I → V) (a : V) : ℝ := (symbolCount w a : ℝ) / Fintype.card I

theorem mem_typeClass_self (w : I → V) : w ∈ typeClass w := fun _ => rfl

section Counts

variable [Fintype I]

theorem symbolCount_eq_card_filter [DecidableEq V] (w : I → V) (a : V) :
    symbolCount w a = (univ.filter fun i => w i = a).card := by
  rw [symbolCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem symbolCount_le (w : I → V) (a : V) : symbolCount w a ≤ Fintype.card I := by
  classical
  rw [symbolCount_eq_card_filter]; exact card_le_univ _

theorem sum_symbolCount [Fintype V] (w : I → V) : ∑ a, symbolCount w a = Fintype.card I := by
  classical
  simp only [symbolCount, Nat.card_eq_fintype_card, ← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv w)

/-- Two words have the same type exactly when they differ by a permutation of
positions. -/
theorem mem_typeClass_iff_exists_perm (z w : I → V) :
    z ∈ typeClass w ↔ ∃ σ : Equiv.Perm I, w ∘ σ = z := by
  classical
  constructor
  · intro counts
    let e (a : V) : {i // z i = a} ≃ {i // w i = a} :=
      Fintype.equivOfCardEq (by simpa only [symbolCount, Nat.card_eq_fintype_card] using counts a)
    exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩
  · rintro ⟨σ, rfl⟩ a
    exact Nat.card_congr (Equiv.subtypeEquivOfSubtype (p := fun i => w i = a) σ)

theorem symbolCount_comp_perm (w : I → V) (σ : Equiv.Perm I) (a : V) :
    symbolCount (w ∘ σ) a = symbolCount w a :=
  (mem_typeClass_iff_exists_perm _ _).2 ⟨σ, rfl⟩ a

theorem empiricalLaw_nonneg (w : I → V) (a : V) : 0 ≤ empiricalLaw w a := by
  unfold empiricalLaw; positivity

theorem sum_empiricalLaw [Fintype V] [Nonempty I] (w : I → V) : ∑ a, empiricalLaw w a = 1 := by
  unfold empiricalLaw
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_symbolCount]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

theorem isProbVec_empiricalLaw [Fintype V] [Nonempty I] (w : I → V) : IsProbVec (empiricalLaw w) :=
  ⟨empiricalLaw_nonneg w, sum_empiricalLaw w⟩

/-- The iid mass of a word depends only on its counts. -/
theorem tensor_const_eq_prod_pow [Fintype V] (p : V → ℝ) (w : I → V) :
    tensor (fun _ : I => p) w = ∏ a, p a ^ symbolCount w a := by
  classical
  unfold tensor
  rw [← Fintype.prod_fiberwise' w p]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [symbolCount, Nat.card_eq_fintype_card]
  simp

/-- The number of words of a type is the multinomial coefficient of its counts. -/
theorem card_typeClass [Fintype V] [DecidableEq I] [DecidableEq V] (w : I → V) :
    Nat.card (typeClass w) = Nat.multinomial univ (symbolCount w) := by
  let G := (Equiv.Perm I)ᵈᵐᵃ
  have orbit : MulAction.orbit G w = typeClass w := by
    ext z
    constructor
    · rintro ⟨g, hg⟩
      exact (mem_typeClass_iff_exists_perm z w).2 ⟨DomMulAct.mk.symm g, hg⟩
    · intro hz
      obtain ⟨σ, hσ⟩ := (mem_typeClass_iff_exists_perm z w).1 hz
      exact ⟨DomMulAct.mk σ, hσ⟩
  have stabilizer : Nat.card (MulAction.stabilizer G w) = ∏ a, (symbolCount w a).factorial := by
    let e : (MulAction.stabilizer G w) ≃ {g : Equiv.Perm I // w ∘ g = w} :=
      Equiv.subtypeEquiv DomMulAct.mk.symm (fun _ => DomMulAct.mem_stabilizer_iff)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, DomMulAct.stabilizer_card]
    simp [symbolCount, Nat.card_eq_fintype_card]
  have group : Nat.card G = (Fintype.card I).factorial := by
    rw [Nat.card_congr (DomMulAct.mk.symm : G ≃ Equiv.Perm I), Nat.card_perm,
      Nat.card_eq_fintype_card]
  have raw := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G w)
  rw [Nat.card_prod, stabilizer, orbit, group] at raw
  have factorial : 0 < ∏ a, (symbolCount w a).factorial :=
    prod_pos (fun a _ => Nat.factorial_pos (symbolCount w a))
  have spec := Nat.multinomial_spec (univ : Finset V) (symbolCount w)
  rw [sum_symbolCount] at spec
  apply Nat.eq_of_mul_eq_mul_right factorial
  exact raw.trans ((Nat.mul_comm _ _).trans spec).symm

/-- The number of types of words indexed by `I` is at most `(|I| + 1)^|V|`. -/
theorem card_symbolCount_image_le [DecidableEq I] [Fintype V] [DecidableEq V] :
    (univ.image fun w : I → V => symbolCount w).card ≤ (Fintype.card I + 1) ^ Fintype.card V := by
  classical
  have sub : (univ.image fun w : I → V => symbolCount w) ⊆
      Fintype.piFinset fun _ : V => range (Fintype.card I + 1) := by
    intro c hc
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hc
    exact Fintype.mem_piFinset.mpr fun a =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (symbolCount_le w a))
  refine (card_le_card sub).trans_eq ?_
  rw [Fintype.card_piFinset, prod_const, card_range, card_univ]

end Counts

section Mass

variable [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- The iid mass of a type class is the multinomial coefficient times the common
mass of its words. No condition on `p` is used. -/
theorem eventMass_typeClass (p : V → ℝ) (w : I → V) :
    eventMass (tensor fun _ : I => p) (typeClass w) =
      (Nat.multinomial univ (symbolCount w) : ℝ) * ∏ a, p a ^ symbolCount w a := by
  classical
  let T := univ.filter (fun z : I → V => z ∈ typeClass w)
  have cardT : T.card = Nat.card (typeClass w) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [eventMass_eq_sum_filter]
  change (∑ z ∈ T, tensor (fun _ : I => p) z) = _
  calc
    _ = ∑ _z ∈ T, ∏ a, p a ^ symbolCount w a := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [tensor_const_eq_prod_pow]
      exact Finset.prod_congr rfl fun a _ => by rw [(Finset.mem_filter.mp hz).2 a]
    _ = _ := by rw [sum_const, nsmul_eq_mul, cardT, card_typeClass]

/-- The type class of `w` under iid draws from `p` has `exp(-n KL(q ‖ p))` times
its mass under iid draws from the type `q` of `w`, whenever `p` is positive on
every symbol `w` uses. -/
theorem eventMass_typeClass_eq_exp_mul [Nonempty I] (p : V → ℝ) (w : I → V)
    (support : ∀ a, 0 < symbolCount w a → 0 < p a) :
    eventMass (tensor fun _ : I => p) (typeClass w) =
      Real.exp (-(Fintype.card I : ℝ) * kl (empiricalLaw w) p) *
        eventMass (tensor fun _ : I => empiricalLaw w) (typeClass w) := by
  set q := empiricalLaw w with hq
  set n : ℝ := (Fintype.card I : ℝ) with hn
  have npos : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have factors (a : V) : p a ^ symbolCount w a =
      Real.exp (-n * (q a * Real.log (q a / p a))) * q a ^ symbolCount w a := by
    by_cases zero : symbolCount w a = 0
    · simp [q, empiricalLaw, zero]
    · have qa : 0 < q a := div_pos (by exact_mod_cast Nat.pos_of_ne_zero zero) npos
      have pa := support a (Nat.pos_of_ne_zero zero)
      have exponent : -n * (q a * Real.log (q a / p a)) =
          -((symbolCount w a : ℝ) * Real.log (q a / p a)) := by
        have scale : n * q a = symbolCount w a := by
          rw [hq, empiricalLaw, ← hn]; field_simp
        rw [neg_mul, ← mul_assoc, scale]
      rw [exponent, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (div_pos qa pa), div_pow]
      field_simp [qa.ne', pa.ne']
  rw [eventMass_typeClass, eventMass_typeClass]
  simp only [kl, Finset.mul_sum, Real.exp_sum]
  rw [mul_left_comm, ← prod_mul_distrib]
  exact congrArg (fun x : ℝ => (Nat.multinomial univ (symbolCount w) : ℝ) * x)
    (Finset.prod_congr rfl fun a _ => factors a)

private theorem pow_div_factorial_le_at_own_count (m k : ℕ) :
    (m : ℝ) ^ k / (k.factorial : ℝ) ≤ (m : ℝ) ^ m / (m.factorial : ℝ) := by
  let f (k : ℕ) := (m : ℝ) ^ k / (k.factorial : ℝ)
  have nonneg (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  have step (j : ℕ) : f (j + 1) = (m : ℝ) / (j + 1) * f j := by
    dsimp only [f]
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    have hf : (j.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have down : AntitoneOn f (Set.Ici m) := by
    apply antitoneOn_nat_Ici_of_succ_le
    intro j hj
    rw [step]
    exact mul_le_of_le_one_left (nonneg j)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast hj.trans (Nat.le_succ j)))
  have up : Monotone (fun j => f (min j m)) := by
    apply monotone_nat_of_le_succ
    intro j
    by_cases hj : j < m
    · simp only [min_eq_left hj.le, min_eq_left (Nat.succ_le_of_lt hj)]
      rw [step]
      exact le_mul_of_one_le_left (nonneg j)
        ((one_le_div (by positivity)).mpr (by exact_mod_cast Nat.succ_le_of_lt hj))
    · have hm : m ≤ j := Nat.le_of_not_gt hj
      simp only [min_eq_right hm, min_eq_right (hm.trans (Nat.le_succ j)), le_refl]
  change f k ≤ f m
  rcases le_total k m with hk | hk
  · simpa only [min_eq_left hk, min_self] using up hk
  · exact down (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk) hk

/-- Under iid draws from its own type, a word's type class is a mode among the
type classes. -/
theorem eventMass_typeClass_le_self [Nonempty I] (w z : I → V) :
    eventMass (tensor fun _ : I => empiricalLaw w) (typeClass z) ≤
      eventMass (tensor fun _ : I => empiricalLaw w) (typeClass w) := by
  set n := Fintype.card I
  let f (a : V) (k : ℕ) := (symbolCount w a : ℝ) ^ k / (k.factorial : ℝ)
  have nz : (n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have formula (u : I → V) :
      eventMass (tensor fun _ : I => empiricalLaw w) (typeClass u) =
        ((n.factorial : ℝ) / (n : ℝ) ^ n) * ∏ a, f a (symbolCount u a) := by
    have spec : (∏ a, ((symbolCount u a).factorial : ℝ)) *
        (Nat.multinomial univ (symbolCount u) : ℝ) = n.factorial := by
      exact_mod_cast (Nat.multinomial_spec (univ : Finset V) (symbolCount u)).trans
        (congrArg Nat.factorial (sum_symbolCount u))
    have fnz : (∏ a, ((symbolCount u a).factorial : ℝ)) ≠ 0 := by positivity
    have coeff : (Nat.multinomial univ (symbolCount u) : ℝ) =
        (n.factorial : ℝ) / ∏ a, ((symbolCount u a).factorial : ℝ) := by
      apply (eq_div_iff fnz).mpr
      rw [mul_comm]
      exact spec
    rw [eventMass_typeClass, coeff]
    simp only [empiricalLaw, f, div_pow, prod_div_distrib, prod_pow_eq_pow_sum, sum_symbolCount]
    ring
  rw [formula, formula]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact prod_le_prod₀ (fun a _ => by dsimp [f]; positivity)
    (fun a _ => pow_div_factorial_le_at_own_count _ _)

/-- Under iid draws from its own type, a word's type class has mass at least
`(n + 1)^-|V|`. -/
theorem inv_le_eventMass_typeClass_self [Nonempty I] (w : I → V) :
    (((Fintype.card I : ℝ) + 1) ^ Fintype.card V)⁻¹ ≤
      eventMass (tensor fun _ : I => empiricalLaw w) (typeClass w) := by
  set P := tensor fun _ : I => empiricalLaw w
  set best := eventMass P (typeClass w)
  have nonneg : ∀ z, 0 ≤ P z := tensor_nonneg _ fun _ => empiricalLaw_nonneg w
  let C := univ.image fun z : I → V => symbolCount z
  have total : ∑ c ∈ C, eventMass P {z | symbolCount z = c} = 1 := by
    have h := (isProbVec_tensor fun _ : I => isProbVec_empiricalLaw w).sum_eq_one
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : I → V => symbolCount z)
      (t := C) (fun z _ => Finset.mem_image_of_mem _ (Finset.mem_univ z))] at h
    rw [← h]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [eventMass_eq_sum_filter]
    exact Finset.sum_congr (Finset.filter_congr fun z _ => Iff.rfl) fun _ _ => rfl
  have each (c : V → ℕ) (hc : c ∈ C) : eventMass P {z | symbolCount z = c} ≤ best := by
    obtain ⟨z0, -, rfl⟩ := Finset.mem_image.mp hc
    have same : {z : I → V | symbolCount z = symbolCount z0} = typeClass z0 := by
      ext z; exact ⟨fun h a => congrFun h a, fun h => funext h⟩
    rw [same]; exact eventMass_typeClass_le_self w z0
  have hC : (C.card : ℝ) ≤ ((Fintype.card I : ℝ) + 1) ^ Fintype.card V := by
    have h := card_symbolCount_image_le (I := I) (V := V)
    exact_mod_cast h
  have upper : 1 ≤ ((Fintype.card I : ℝ) + 1) ^ Fintype.card V * best := by
    calc (1 : ℝ) = ∑ c ∈ C, eventMass P {z | symbolCount z = c} := total.symm
      _ ≤ ∑ _c ∈ C, best := Finset.sum_le_sum each
      _ = C.card * best := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (eventMass_nonneg nonneg _)
  have den : 0 < ((Fintype.card I : ℝ) + 1) ^ Fintype.card V := by positivity
  rw [inv_eq_one_div, div_le_iff₀ den]
  linarith [mul_comm best (((Fintype.card I : ℝ) + 1) ^ Fintype.card V)]

/-- The type class of `w` has iid mass at most `exp(-n KL(q ‖ p))`, where `q` is
the type of `w`. Only `p ≥ 0` is used: when `p` vanishes on a symbol `w` uses
the class has mass zero. -/
theorem eventMass_typeClass_le_exp_kl [Nonempty I] {p : V → ℝ} (hp : ∀ a, 0 ≤ p a)
    (w : I → V) :
    eventMass (tensor fun _ : I => p) (typeClass w) ≤
      Real.exp (-(Fintype.card I : ℝ) * kl (empiricalLaw w) p) := by
  by_cases support : ∀ a, 0 < symbolCount w a → 0 < p a
  · rw [eventMass_typeClass_eq_exp_mul p w support]
    refine mul_le_of_le_one_right (Real.exp_nonneg _) ?_
    calc _ ≤ eventMass (tensor fun _ : I => empiricalLaw w) Set.univ :=
          eventMass_mono (tensor_nonneg _ fun _ => empiricalLaw_nonneg w) (Set.subset_univ _)
      _ = 1 := by
          rw [eventMass_univ, (isProbVec_tensor fun _ : I => isProbVec_empiricalLaw w).sum_eq_one]
  · push Not at support
    obtain ⟨a, count, zero⟩ := support
    have pa : p a = 0 := le_antisymm zero (hp a)
    rw [eventMass_typeClass, Finset.prod_eq_zero (Finset.mem_univ a)
      (by rw [pa]; exact zero_pow (Nat.pos_iff_ne_zero.mp count)), mul_zero]
    exact Real.exp_nonneg _

/-- The type class of `w` has iid mass at least `exp(-n KL(q ‖ p)) / (n + 1)^|V|`,
where `q` is the type of `w`, whenever `p ≥ 0` is positive on the symbols `w` uses. -/
theorem exp_kl_div_le_eventMass_typeClass [Nonempty I] (p : V → ℝ) (w : I → V)
    (support : ∀ a, 0 < symbolCount w a → 0 < p a) :
    Real.exp (-(Fintype.card I : ℝ) * kl (empiricalLaw w) p) /
        ((Fintype.card I : ℝ) + 1) ^ Fintype.card V ≤
      eventMass (tensor fun _ : I => p) (typeClass w) := by
  rw [eventMass_typeClass_eq_exp_mul p w support, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_le_eventMass_typeClass_self w) (Real.exp_nonneg _)

/-- The finite-sample Sanov bound: an event all of whose words have type at KL
distance at least `D` from `p ≥ 0` has iid mass at most `(n + 1)^|V| exp(-n D)`. -/
theorem eventMass_le_of_kl_ge [Nonempty I] {p : V → ℝ} (hp : ∀ a, 0 ≤ p a) (E : Set (I → V))
    {D : ℝ} (far : ∀ w ∈ E, D ≤ kl (empiricalLaw w) p) :
    eventMass (tensor fun _ : I => p) E ≤
      ((Fintype.card I : ℝ) + 1) ^ Fintype.card V * Real.exp (-(Fintype.card I : ℝ) * D) := by
  classical
  set P := tensor fun _ : I => p
  have nonneg : ∀ z, 0 ≤ P z := tensor_nonneg _ fun _ => hp
  let C := univ.image fun z : I → V => symbolCount z
  have split : eventMass P E = ∑ c ∈ C, eventMass P {z | z ∈ E ∧ symbolCount z = c} := by
    rw [eventMass_eq_sum_filter, ← Finset.sum_fiberwise_of_maps_to
      (g := fun z : I → V => symbolCount z) (t := C)
      (fun z _ => Finset.mem_image_of_mem _ (Finset.mem_univ z))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [eventMass_eq_sum_filter, Finset.filter_filter]
    exact Finset.sum_congr (Finset.filter_congr fun z _ => Iff.rfl) fun _ _ => rfl
  have each (c : V → ℕ) : eventMass P {z | z ∈ E ∧ symbolCount z = c} ≤
      Real.exp (-(Fintype.card I : ℝ) * D) := by
    by_cases ne : ∃ z0 ∈ E, symbolCount z0 = c
    · obtain ⟨z0, hz0, rfl⟩ := ne
      calc _ ≤ eventMass P (typeClass z0) :=
            eventMass_mono nonneg fun z hz a =>
              congrFun (show z ∈ E ∧ symbolCount z = symbolCount z0 from hz).2 a
        _ ≤ Real.exp (-(Fintype.card I : ℝ) * kl (empiricalLaw z0) p) :=
            eventMass_typeClass_le_exp_kl hp z0
        _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (far z0 hz0)
            (neg_nonpos.mpr (Nat.cast_nonneg _)))
    · push Not at ne
      have empty : {z | z ∈ E ∧ symbolCount z = c} = (∅ : Set (I → V)) := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact ne z
      rw [empty, eventMass_empty]; exact Real.exp_nonneg _
  have hC : (C.card : ℝ) ≤ ((Fintype.card I : ℝ) + 1) ^ Fintype.card V := by
    have h := card_symbolCount_image_le (I := I) (V := V)
    exact_mod_cast h
  rw [split]
  calc _ ≤ ∑ _c ∈ C, Real.exp (-(Fintype.card I : ℝ) * D) := Finset.sum_le_sum fun c _ => each c
    _ = C.card * Real.exp (-(Fintype.card I : ℝ) * D) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _)

/-- An event containing the type class of `w` has iid mass at least
`exp(-n KL(q ‖ p)) / (n + 1)^|V|`, the lower half of the finite Sanov bound. -/
theorem exp_kl_div_le_eventMass_of_typeClass_subset [Nonempty I] {p : V → ℝ}
    (hp : ∀ a, 0 ≤ p a) {E : Set (I → V)} {w : I → V} (sub : typeClass w ⊆ E)
    (support : ∀ a, 0 < symbolCount w a → 0 < p a) :
    Real.exp (-(Fintype.card I : ℝ) * kl (empiricalLaw w) p) /
        ((Fintype.card I : ℝ) + 1) ^ Fintype.card V ≤
      eventMass (tensor fun _ : I => p) E :=
  (exp_kl_div_le_eventMass_typeClass p w support).trans
    (eventMass_mono (tensor_nonneg _ fun _ => hp) sub)

end Mass


end

end SublogLookahead.Foundations.Probability
