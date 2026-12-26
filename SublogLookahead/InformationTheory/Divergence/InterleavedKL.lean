module

public import SublogLookahead.Foundations.Divergence.FiniteConditionalKL
public import SublogLookahead.InformationTheory.Divergence.InterleavedKLStatement

@[expose] public section

/-! # The interleaved relative-entropy budget -/

namespace SublogLookahead.InformationTheory.Divergence

open Finset Foundations.Divergence Foundations.Probability
open scoped Classical

noncomputable section

/-- The classical observation mass agrees with finite pushforward under
any decidable equality instance on the output type. -/
theorem observationMass_eq_pushMass {Ω A : Type*} [Fintype Ω] [d : DecidableEq A]
    (f : Ω → A) (Q : Ω → ℝ) : observationMass f Q = pushMass f Q := by
  unfold observationMass
  rw [Subsingleton.elim (Classical.decEq A) d]

/-- Finite observations preserve total mass. -/
theorem observationMass_sum {Ω A : Type*} [Fintype Ω] [Fintype A]
    (f : Ω → A) (Q : Ω → ℝ) : ∑ a, observationMass f Q a = ∑ ω, Q ω := by
  letI : DecidableEq A := Classical.decEq A
  exact pushMass_sum f Q

/-- Observed masses are nonnegative when their original masses are. -/
theorem observationMass_nonneg {Ω A : Type*} [Fintype Ω] (f : Ω → A)
    {Q : Ω → ℝ} (hQ : ∀ ω, 0 ≤ Q ω) (a : A) : 0 ≤ observationMass f Q a := by
  letI : DecidableEq A := Classical.decEq A
  exact pushMass_nonneg f hQ a

/-- An observation inherits support inclusion from the underlying laws. -/
theorem observationMass_support {Ω A : Type*} [Fintype Ω] (f : Ω → A)
    {Q P : Ω → ℝ} (hQ : ∀ ω, 0 ≤ Q ω) (hP : ∀ ω, 0 ≤ P ω)
    (dom : ∀ ω, 0 < Q ω → 0 < P ω) {a : A}
    (h : 0 < observationMass f Q a) : 0 < observationMass f P a := by
  letI : DecidableEq A := Classical.decEq A
  exact pushMass_support f hQ hP dom h

private theorem kl_observationMass_le {Ω A : Type*} [Fintype Ω] [Fintype A]
    (f : Ω → A) (Q P : Ω → ℝ) (hQ : ∀ ω, 0 ≤ Q ω) (hP : ∀ ω, 0 ≤ P ω)
    (dom : ∀ ω, 0 < Q ω → 0 < P ω) :
    kl (observationMass f Q) (observationMass f P) ≤ kl Q P := by
  letI : DecidableEq A := Classical.decEq A
  exact kl_pushMass_le f Q P hQ hP dom

private theorem kl_observationMass_comp_equiv {Ω A B : Type*}
    [Fintype Ω] [Fintype A] [Fintype B] (f : Ω → A) (e : A ≃ B) (Q P : Ω → ℝ) :
    kl (observationMass (e ∘ f) Q) (observationMass (e ∘ f) P) =
      kl (observationMass f Q) (observationMass f P) := by
  letI : DecidableEq A := Classical.decEq A
  letI : DecidableEq B := Classical.decEq B
  exact kl_pushMass_comp_equiv f e Q P

private theorem entropy_observationMass_comp_equiv {Ω A B : Type*}
    [Fintype Ω] [Fintype A] [Fintype B] (f : Ω → A) (e : A ≃ B) (Q : Ω → ℝ) :
    entropy (observationMass (e ∘ f) Q) = entropy (observationMass f Q) := by
  letI : DecidableEq A := Classical.decEq A
  letI : DecidableEq B := Classical.decEq B
  exact entropy_pushMass_comp_equiv f e Q

/-- The uncurried joint observation table is the observation mass of the paired readout. -/
theorem jointObservationMass_uncurry {Ω A B : Type*} [Fintype Ω]
    (f : Ω → A) (g : Ω → B) (w : Ω → ℝ) :
    Function.uncurry (jointObservationMass f g w) = observationMass (fun ω => (f ω, g ω)) w := by
  funext p
  rcases p with ⟨a, b⟩
  simp only [Function.uncurry_apply_pair, jointObservationMass]

/-- The row sum of a joint observation table is its first marginal. -/
theorem jointObservationMass_fst {Ω A B : Type*} [Fintype Ω] [Fintype B]
    (f : Ω → A) (g : Ω → B) (w : Ω → ℝ) (a : A) :
    (∑ b, jointObservationMass f g w a b) = observationMass f w a := by
  simp only [jointObservationMass, observationMass, pushMass, Prod.mk.injEq]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  by_cases h : f ω = a <;> simp [h]

/-- Summing out the second coordinate of the history leaves the joint
table of the coarser history and the next observation. -/
theorem jointObservationMass_forget {Ω A B C : Type*} [Fintype Ω] [Fintype C]
    (f : Ω → A) (g : Ω → C) (x : Ω → B) (w : Ω → ℝ) (a : A) (b : B) :
    (∑ c, jointObservationMass (fun ω => (f ω, g ω)) x w (a, c) b) =
      jointObservationMass f x w a b := by
  simp only [jointObservationMass, observationMass, pushMass, Prod.mk.injEq]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  by_cases hf : f ω = a <;> by_cases hx : x ω = b <;> simp [hf, hx]

/-- The increase in relative entropy when reading a new observation is
the expected divergence of its row under the two laws. -/
theorem kl_jointObservation_eq_add {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (f : Ω → A) (g : Ω → B) (Q P : Ω → ℝ) (K : A → B → ℝ)
    (hq : ∀ ω, 0 ≤ Q ω) (hp : ∀ ω, 0 ≤ P ω) (dom : ∀ ω, 0 < Q ω → 0 < P ω)
    (factor : ∀ a b, jointObservationMass f g P a b = observationMass f P a * K a b) :
    kl (observationMass (fun ω => (f ω, g ω)) Q) (observationMass (fun ω => (f ω, g ω)) P) =
      kl (observationMass f Q) (observationMass f P) +
      ∑ a, observationMass f Q a * kl (fun b => jointObservationMass f g Q a b / observationMass f Q a) (K a) := by
  have h := kl_joint_eq_kl_marginal_add_rows
    (jointObservationMass f g Q) (jointObservationMass f g P) K
    (fun a b => observationMass_nonneg _ hq _) (fun a b => observationMass_nonneg _ hp _)
    (fun a b => observationMass_support _ hq hp dom)
    (fun a b => by rw [jointObservationMass_fst]; exact factor a b)
  simpa only [jointObservationMass_uncurry, jointObservationMass_fst] using h

private def blockHistoryEquiv (M X Y : Type*) (b : ℕ) :
    (M × (Fin (b + 1) → X)) × (Fin (b + 1) → Y) ≃
      (((M × (Fin b → X)) × (Fin b → Y)) × X) × Y where
  toFun p := ⟨⟨⟨⟨p.1.1, Fin.init p.1.2⟩, Fin.init p.2⟩, p.1.2 (Fin.last b)⟩, p.2 (Fin.last b)⟩
  invFun p := ⟨⟨p.1.1.1.1, Fin.snoc p.1.1.1.2 p.1.2⟩, Fin.snoc p.1.1.2 p.2⟩
  left_inv := by
    rintro ⟨⟨m, x⟩, y⟩
    simp only [Fin.snoc_init_self]
  right_inv := by
    rintro ⟨⟨⟨⟨m, x⟩, y⟩, a⟩, b⟩
    simp only [Fin.init_snoc, Fin.snoc_last]

private theorem sum_fin_step_sub (value : ℕ → ℝ) (n : ℕ) :
    (∑ b : Fin n, (value (b.val + 1) - value b.val)) = value n - value 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, ih]
    ring

/-- The entropy gained from past side observations and the current-side
conditional divergences share a single whole-law relative-entropy budget. -/
theorem interleavedKLBudget : InterleavedKLBudget := by
  intro Ω M X Y _ _ _ _ n message source side Q P hQ hP dom sourceRow sideRow hsrc _
  dsimp only
  let hist (b : Fin n) := blockHistory message source side b.val b.isLt.le
  let core (b : Fin n) := blockSourceHistory message source b.val b.isLt.le
  let present (b : Fin n) := fun ω => (hist b ω, source ω b)
  let leak (b : Fin n) :=
    conditionalEntropy (jointObservationMass (core b) (fun ω => source ω b) Q) -
      conditionalEntropy (jointObservationMass (hist b) (fun ω => source ω b) Q)
  let sideCost (b : Fin n) :=
    ∑ c, observationMass (present b) Q c *
      kl (fun y => jointObservationMass (present b) (fun ω => side ω b) Q c y /
        observationMass (present b) Q c) (sideRow c.2)
  change (∀ b c x, jointObservationMass (hist b) (fun ω => source ω b) P c x =
    observationMass (hist b) P c * sourceRow b c.1 x) → _
  intro sourceFactor sideFactor
  change (∑ b, leak b) + (∑ b, sideCost b) ≤ kl Q P
  let value (b : ℕ) :=
    if hb : b ≤ n then
      kl (observationMass (blockHistory message source side b hb) Q)
        (observationMass (blockHistory message source side b hb) P)
    else 0
  have step (b : Fin n) : leak b + sideCost b ≤ value (b.val + 1) - value b.val := by
    let J (c : M × (Fin b.val → X)) (ys : Fin b.val → Y) (x : X) :=
      jointObservationMass (hist b) (fun ω => source ω b) Q (c, ys) x
    have Jnonneg (c) (ys) (x) : 0 ≤ J c ys x := observationMass_nonneg _ hQ.nonneg _
    have Jdom (c) (ys) (x) (h : 0 < J c ys x) : 0 < sourceRow b c x := by
      have pos : 0 < jointObservationMass (hist b) (fun ω => source ω b) P (c, ys) x :=
        observationMass_support _ hQ.nonneg hP.nonneg dom h
      rw [sourceFactor b (c, ys) x] at pos
      exact pos_of_mul_pos_right pos (observationMass_nonneg _ hP.nonneg _)
    have forget (c) (x) : (∑ ys, J c ys x) =
        jointObservationMass (core b) (fun ω => source ω b) Q c x :=
      jointObservationMass_forget (core b) (fun ω => (hist b ω).2) _ Q c x
    have remainder : 0 ≤ ∑ c, (∑ x, ∑ ys, J c ys x) *
        kl (fun x => (∑ ys, J c ys x) / ∑ x', ∑ ys, J c ys x') (sourceRow b c) := by
      apply kl_rows_nonneg _ _ (fun c x => sum_nonneg (fun ys _ => Jnonneg c ys x))
        (hsrc b).nonneg _ (fun c _ => (hsrc b).sum_eq_one c |>.le)
      intro c x hp
      obtain ⟨ys, -, hys⟩ := (sum_pos_iff_of_nonneg fun ys _ => Jnonneg c ys x).mp hp
      exact Jdom c ys x hys
    have lower : leak b ≤
        ∑ c, observationMass (hist b) Q c *
          kl (fun x => jointObservationMass (hist b) (fun ω => source ω b) Q c x /
            observationMass (hist b) Q c) (sourceRow b c.1) := by
      have iden := kl_rows_forget_history J (sourceRow b) Jnonneg Jdom
      simp_rw [forget] at iden
      simp_rw [forget] at remainder
      dsimp only [J] at iden
      simp_rw [jointObservationMass_fst] at iden remainder
      exact (le_add_of_nonneg_right remainder).trans_eq iden.symm
    have sourceStep := kl_jointObservation_eq_add (hist b) (fun ω => source ω b) Q P
      (fun c x => sourceRow b c.1 x) hQ.nonneg hP.nonneg dom (sourceFactor b)
    have sideStep := kl_jointObservation_eq_add (present b) (fun ω => side ω b) Q P
      (fun c y => sideRow c.2 y) hQ.nonneg hP.nonneg dom (sideFactor b)
    have hnext : b.val + 1 ≤ n := b.isLt
    have historyStep : (fun ω => (present b ω, side ω b)) =
        blockHistoryEquiv M X Y b.val ∘ blockHistory message source side (b.val + 1) hnext :=
      rfl
    have next : value (b.val + 1) =
        kl (observationMass (fun ω => (present b ω, side ω b)) Q)
          (observationMass (fun ω => (present b ω, side ω b)) P) := by
      rw [show value (b.val + 1) = kl
          (observationMass (blockHistory message source side (b.val + 1) hnext) Q)
          (observationMass (blockHistory message source side (b.val + 1) hnext) P) from dite_eq_left hnext,
        historyStep, kl_observationMass_comp_equiv]
    have prev : value b.val = kl (observationMass (hist b) Q) (observationMass (hist b) P) := dite_eq_left b.isLt.le
    change kl (observationMass (present b) Q) (observationMass (present b) P) = _ at sourceStep
    change kl (observationMass (fun ω => (present b ω, side ω b)) Q)
      (observationMass (fun ω => (present b ω, side ω b)) P) =
        kl (observationMass (present b) Q) (observationMass (present b) P) + sideCost b at sideStep
    rw [next, prev, sideStep, sourceStep]
    linarith only [lower]
  have stop : value n ≤ kl Q P := by
    rw [show value n = kl (observationMass (blockHistory message source side n le_rfl) Q)
      (observationMass (blockHistory message source side n le_rfl) P) from dite_eq_left le_rfl]
    exact kl_observationMass_le _ Q P hQ.nonneg hP.nonneg dom
  have start : 0 ≤ value 0 := by
    rw [show value 0 = kl (observationMass (blockHistory message source side 0 n.zero_le) Q)
      (observationMass (blockHistory message source side 0 n.zero_le) P) from dite_eq_left n.zero_le]
    apply kl_nonneg (observationMass_nonneg _ hQ.nonneg) (observationMass_nonneg _ hP.nonneg)
    · intro c h
      exact le_antisymm (le_of_not_gt fun hpos =>
        (observationMass_support _ hQ.nonneg hP.nonneg dom hpos).ne' h) (observationMass_nonneg _ hQ.nonneg _)
    · simp only [observationMass_sum, hQ.sum_eq_one, hP.sum_eq_one, le_refl]
  calc
    _ = ∑ b : Fin n, (leak b + sideCost b) := by rw [sum_add_distrib]
    _ ≤ ∑ b : Fin n, (value (b.val + 1) - value b.val) := sum_le_sum fun b _ => step b
    _ = value n - value 0 := sum_fin_step_sub _ _
    _ ≤ kl Q P := (sub_le_self _ start).trans stop

/-- Conditional entropy of an observed column is joint entropy minus the
entropy of the conditioning observation. -/
theorem conditionalEntropy_jointObservation_eq_sub {Ω A B : Type*}
    [Fintype Ω] [Fintype A] [Fintype B] (f : Ω → A) (g : Ω → B) (Q : Ω → ℝ)
    (hQ : ∀ ω, 0 ≤ Q ω) :
    conditionalEntropy (jointObservationMass f g Q) =
      entropy (observationMass (fun ω => (f ω, g ω)) Q) - entropy (observationMass f Q) := by
  have chain := entropy_uncurry_eq_add (J := jointObservationMass f g Q)
    (fun a b => observationMass_nonneg _ hQ _)
  simp only [jointObservationMass_uncurry, jointObservationMass_fst] at chain
  linarith only [chain]

/-- Revealing a pair of finite observations can be charged one coordinate
at a time. -/
theorem conditionalEntropy_jointObservation_prod {Ω A B C : Type*}
    [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
    (f : Ω → A) (g : Ω → B) (h : Ω → C) (Q : Ω → ℝ) (hQ : ∀ ω, 0 ≤ Q ω) :
    conditionalEntropy (jointObservationMass f (fun ω => (g ω, h ω)) Q) =
      conditionalEntropy (jointObservationMass f g Q) +
      conditionalEntropy (jointObservationMass (fun ω => (f ω, g ω)) h Q) := by
  simp_rw [conditionalEntropy_jointObservation_eq_sub _ _ _ hQ]
  have eq := entropy_observationMass_comp_equiv (fun ω => ((f ω, g ω), h ω)) (Equiv.prodAssoc A B C) Q
  change entropy (observationMass (fun ω => (f ω, g ω, h ω)) Q) =
    entropy (observationMass (fun ω => ((f ω, g ω), h ω)) Q) at eq
  linarith only [eq]

/-- Conditional entropy of an observation is bounded by its alphabet size. -/
theorem conditionalEntropy_jointObservation_le_log_card {Ω A B : Type*}
    [Fintype Ω] [Fintype A] [Fintype B] [Nonempty B] (f : Ω → A) (g : Ω → B)
    (Q : Ω → ℝ) (hQ : IsProbVec Q) :
    conditionalEntropy (jointObservationMass f g Q) ≤ Real.log (Fintype.card B) := by
  apply conditionalEntropy_le_log_card _ (fun a b => observationMass_nonneg _ hQ.nonneg _)
  simp_rw [jointObservationMass_fst]
  rw [observationMass_sum, hQ.sum_eq_one]

private def blockSourceHistoryEquiv (M X : Type*) (b : ℕ) :
    (M × (Fin (b + 1) → X)) ≃ (M × (Fin b → X)) × X where
  toFun h := ((h.1, Fin.init h.2), h.2 (Fin.last b))
  invFun h := (h.1.1, Fin.snoc h.1.2 h.2)
  left_inv := by
    rintro ⟨m, x⟩
    simp only [Fin.snoc_init_self]
  right_inv := by
    rintro ⟨⟨m, x⟩, a⟩
    simp only [Fin.init_snoc, Fin.snoc_last]

/-- With a whole-word message known first, the conditional entropy of the
source blocks is the sum of the source-block entropies given the true past
and that same message. The message can depend on the entire word. -/
theorem conditionalEntropy_blockSourceHistory {Ω M X : Type*}
    [Fintype Ω] [Fintype M] [Fintype X] {n : ℕ} (message : Ω → M)
    (source : Ω → Fin n → X) (Q : Ω → ℝ) (hQ : ∀ ω, 0 ≤ Q ω) :
    conditionalEntropy (jointObservationMass message source Q) =
      ∑ b : Fin n, conditionalEntropy (jointObservationMass
        (blockSourceHistory message source b.val b.isLt.le) (fun ω => source ω b) Q) := by
  let value (b : ℕ) :=
    if hb : b ≤ n then entropy (observationMass (blockSourceHistory message source b hb) Q) else 0
  have step (b : Fin n) : conditionalEntropy (jointObservationMass
      (blockSourceHistory message source b.val b.isLt.le) (fun ω => source ω b) Q) =
      value (b.val + 1) - value b.val := by
    have hnext : b.val + 1 ≤ n := b.isLt
    have eq : (fun ω => (blockSourceHistory message source b.val b.isLt.le ω, source ω b)) =
        blockSourceHistoryEquiv M X b.val ∘ blockSourceHistory message source (b.val + 1) hnext :=
      rfl
    rw [conditionalEntropy_jointObservation_eq_sub _ _ _ hQ, eq, entropy_observationMass_comp_equiv,
      show value (b.val + 1) = _ from dite_eq_left hnext, show value b.val = _ from dite_eq_left b.isLt.le]
  have stop : value n = entropy (observationMass (fun ω => (message ω, source ω)) Q) := dite_eq_left le_rfl
  have start : value 0 = entropy (observationMass message Q) := by
    let e : M × (Fin 0 → X) ≃ M :=
      ⟨Prod.fst, fun m => (m, Fin.elim0), fun p => Prod.ext rfl (Subsingleton.elim _ _), fun _ => rfl⟩
    rw [show value 0 = entropy (observationMass (blockSourceHistory message source 0 n.zero_le) Q)
      from dite_eq_left n.zero_le]
    exact (entropy_observationMass_comp_equiv (blockSourceHistory message source 0 n.zero_le) e Q).symm
  simp_rw [step]
  rw [sum_fin_step_sub, stop, start, conditionalEntropy_jointObservation_eq_sub _ _ _ hQ]

/-- Additional finite history can only decrease the conditional entropy of
the next observation. -/
theorem conditionalEntropy_jointObservation_le_forget {Ω A B C : Type*}
    [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
    (f : Ω → A) (g : Ω → C) (x : Ω → B) (Q : Ω → ℝ) (hQ : ∀ ω, 0 ≤ Q ω) :
    conditionalEntropy (jointObservationMass (fun ω => (f ω, g ω)) x Q) ≤
      conditionalEntropy (jointObservationMass f x Q) := by
  let J (a : A) (c : C) (b : B) :=
    jointObservationMass (fun ω => (f ω, g ω)) x Q (a, c) b
  have result := conditionalEntropy_forget_history J (fun a c b => observationMass_nonneg _ hQ _)
  dsimp only [J] at result
  simpa only [jointObservationMass_forget] using result

/-- The expected column-row divergence from a stochastic reference is
nonnegative under reference support inclusion. -/
theorem kl_jointObservation_rows_nonneg {Ω A B : Type*}
    [Fintype Ω] [Fintype A] [Fintype B]
    (f : Ω → A) (g : Ω → B) (Q P : Ω → ℝ) (K : A → B → ℝ)
    (hq : ∀ ω, 0 ≤ Q ω) (hp : ∀ ω, 0 ≤ P ω) (dom : ∀ ω, 0 < Q ω → 0 < P ω)
    (hK : IsRowStochastic K)
    (factor : ∀ a b, jointObservationMass f g P a b = observationMass f P a * K a b) :
    0 ≤ ∑ a, observationMass f Q a * kl (fun b => jointObservationMass f g Q a b / observationMass f Q a) (K a) := by
  have support (a : A) (b : B) (h : 0 < jointObservationMass f g Q a b) :
      0 < K a b := by
    have hp' : 0 < jointObservationMass f g P a b := observationMass_support _ hq hp dom h
    rw [factor a b] at hp'
    exact pos_of_mul_pos_right hp' (observationMass_nonneg _ hp _)
  simpa only [jointObservationMass_fst] using
    kl_rows_nonneg (jointObservationMass f g Q) K
      (fun a b => observationMass_nonneg _ hq _) hK.nonneg support (fun a _ => (hK.sum_eq_one a).le)

/-- The entropy cost of early source blocks after revealing true late symbols
and past side observations, plus the two explicit costs of revealing those
extra observations, bounds the entropy of the source given the message. -/
theorem conditionalEntropy_source_le_early_of_leakage {Ω M V Z Y : Type*}
    [Fintype Ω] [Fintype M] [Fintype V] [Fintype Z] [Fintype Y] [Nonempty V]
    {n : ℕ} (message : Ω → M) (source : Ω → Fin n → V × Z)
    (side : Ω → Fin n → Y) (Q : Ω → ℝ) (hQ : IsProbVec Q) (D : ℝ)
    (leakage : (∑ b : Fin n,
      (conditionalEntropy (jointObservationMass
        (blockSourceHistory message source b.val b.isLt.le) (fun ω => source ω b) Q) -
      conditionalEntropy (jointObservationMass
        (blockHistory message source side b.val b.isLt.le) (fun ω => source ω b) Q))) ≤ D) :
    conditionalEntropy (jointObservationMass message source Q) ≤
      (∑ b : Fin n, conditionalEntropy (jointObservationMass
        (fun ω => (blockHistory message source side b.val b.isLt.le ω, (source ω b).1))
        (fun ω => (source ω b).2) Q)) + (n : ℝ) * Real.log (Fintype.card V) + D := by
  let core (b : Fin n) := blockSourceHistory message source b.val b.isLt.le
  let hist (b : Fin n) := blockHistory message source side b.val b.isLt.le
  let pairEntropy (b : Fin n) := conditionalEntropy (jointObservationMass (hist b) (fun ω => source ω b) Q)
  let earlyEntropy (b : Fin n) := conditionalEntropy (jointObservationMass
    (fun ω => (hist b ω, (source ω b).1)) (fun ω => (source ω b).2) Q)
  let coreEntropy (b : Fin n) := conditionalEntropy (jointObservationMass (core b) (fun ω => source ω b) Q)
  change (∑ b, (coreEntropy b - pairEntropy b)) ≤ D at leakage
  change _ ≤ (∑ b, earlyEntropy b) + _ + _
  have perBlock (b : Fin n) : pairEntropy b ≤ earlyEntropy b + Real.log (Fintype.card V) := by
    have split : pairEntropy b =
        conditionalEntropy (jointObservationMass (hist b) (fun ω => (source ω b).1) Q) +
          earlyEntropy b :=
      conditionalEntropy_jointObservation_prod (hist b) (fun ω => (source ω b).1)
        (fun ω => (source ω b).2) Q hQ.nonneg
    rw [split, add_comm]
    exact add_le_add_right
      (conditionalEntropy_jointObservation_le_log_card (hist b) (fun ω => (source ω b).1) Q hQ) _
  have sumBound := sum_le_sum (fun b (_ : b ∈ univ) => perBlock b)
  rw [sum_add_distrib] at sumBound
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sumBound
  rw [sum_sub_distrib] at leakage
  rw [conditionalEntropy_blockSourceHistory message source Q hQ.nonneg]
  change (∑ b, coreEntropy b) ≤ _
  linarith only [sumBound, leakage]

/-- An unrevealed residual source tail costs at most the logarithm of its
alphabet size, even when the entire message is already known. -/
theorem conditionalEntropy_jointObservation_add_tail_le {Ω M X T : Type*}
    [Fintype Ω] [Fintype M] [Fintype X] [Fintype T] [Nonempty T]
    (message : Ω → M) (source : Ω → X) (tail : Ω → T) (Q : Ω → ℝ) (hQ : IsProbVec Q) :
    conditionalEntropy (jointObservationMass message (fun ω => (source ω, tail ω)) Q) ≤
      conditionalEntropy (jointObservationMass message source Q) + Real.log (Fintype.card T) := by
  rw [conditionalEntropy_jointObservation_prod _ _ _ _ hQ.nonneg]
  exact add_le_add_right
    (conditionalEntropy_jointObservation_le_log_card (fun ω => (message ω, source ω)) tail Q hQ) _

/-- A message drawn from a finite alphabet can reduce source entropy by at
most the logarithm of the alphabet size. Its dependence on the source word
is unrestricted. -/
theorem entropy_pushMass_le_conditional_add_log_message {Ω M X : Type*}
    [Fintype Ω] [Fintype M] [Fintype X] [Nonempty M]
    (message : Ω → M) (source : Ω → X) (Q : Ω → ℝ) (hQ : IsProbVec Q) :
    entropy (observationMass source Q) ≤
      conditionalEntropy (jointObservationMass message source Q) + Real.log (Fintype.card M) := by
  let m := observationMass message Q
  have m_nonneg : ∀ a, 0 ≤ m a := observationMass_nonneg _ hQ.nonneg
  have m_total : ∑ a, m a = 1 := (observationMass_sum message Q).trans hQ.sum_eq_one
  have top : entropy m ≤ Real.log (Fintype.card M) := by
    have h := conditionalEntropy_le_log_card (fun (_ : Unit) a => m a)
      (fun _ => m_nonneg) (by simpa using m_total)
    simpa only [conditionalEntropy, Fintype.sum_unique, m_total, one_div, Real.log_inv,
      mul_neg, sum_neg_distrib, ← entropy_eq_neg_sum] using h
  have sw := entropy_observationMass_comp_equiv (fun ω => (message ω, source ω)) (Equiv.prodComm M X) Q
  change entropy (observationMass (fun ω => (source ω, message ω)) Q) =
    entropy (observationMass (fun ω => (message ω, source ω)) Q) at sw
  have cond := conditionalEntropy_nonneg (J := jointObservationMass source message Q)
    (fun a b => observationMass_nonneg _ hQ.nonneg _)
  rw [conditionalEntropy_jointObservation_eq_sub _ _ _ hQ.nonneg] at cond ⊢
  change _ ≤ _ - entropy m + _
  linarith only [sw, cond, top]

end

end SublogLookahead.InformationTheory.Divergence
