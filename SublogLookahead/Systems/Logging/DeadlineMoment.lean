module

public import SublogLookahead.Foundations.Probability.PrefixProduct
public import SublogLookahead.Foundations.Probability.ExponentialMomentBounds

@[expose] public section

/-! Two exponential moments for decisions made with an advance message.

For the negative moment the entire source is held fixed. The positive
moment instead freezes a single message and averages over independent
source and side blocks. Both calculations allow every past side block. -/

namespace SublogLookahead.Systems.Logging

open Foundations.Execution (Prefix restrict)
open Foundations.Probability
open scoped Classical

noncomputable section

namespace DeadlineMoment

variable {V W : Type*} [Fintype W] {B : ℕ} {K : V → W → ℝ}

/-- Conditional expectation of the exponential of the score total when
each score can use the previous side blocks and the current source block. -/
def frozenMass (K : V → W → ℝ)
    (q : (i : Fin B) → Prefix (fun _ => W) i → V → ℝ) (x : Fin B → V) : ℝ :=
  ∑ y : Fin B → W, ∏ i, K (x i) (y i) * Real.exp (q i (restrict y i) (x i))

theorem frozenMass_nonneg (hK : IsRowStochastic K)
    (q : (i : Fin B) → Prefix (fun _ => W) i → V → ℝ) (x : Fin B → V) :
    0 ≤ frozenMass K q x :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
    mul_nonneg ((hK.row _).nonneg _) (Real.exp_pos _).le

/-- One exponential term per source block suffices even though the
decoder can choose its scores in response to earlier side information. -/
theorem frozenMass_average_le [Fintype V] {p : V → ℝ} (hp : IsProbVec p)
    (hK : IsRowStochastic K)
    (q : (i : Fin B) → Prefix (fun _ => W) i → V → ℝ)
    (positive : ∀ i h, ∑ v, p v * Real.exp (q i h v) ≤ 2) :
    ∑ x : Fin B → V, tensor (fun _ => p) x * frozenMass K q x ≤ (2 : ℝ)^B := by
  let e := Equiv.arrowProdEquivProdArrow (Fin B) (fun _ => V) (fun _ => W)
  let F (i : Fin B) (h : Prefix (fun _ => V × W) i) (z : V × W) :=
    p z.1 * (K z.1 z.2 * Real.exp (q i (fun j hj => (h j hj).2) z.1))
  have hn (i h z) : 0 ≤ F i h z :=
    mul_nonneg (hp.nonneg _) (mul_nonneg ((hK.row _).nonneg _) (Real.exp_pos _).le)
  have row (i h) : ∑ z, F i h z ≤ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [F, ← Finset.mul_sum, ← Finset.sum_mul, (hK.row _).sum_eq_one, one_mul]
    exact positive _ _
  calc
    _ = ∑ z : (Fin B → V) × (Fin B → W),
        tensor (fun _ => p) z.1 *
          ∏ i, K (z.1 i) (z.2 i) * Real.exp (q i (restrict z.2 i) (z.1 i)) := by
      rw [Fintype.sum_prod_type]
      simp only [frozenMass, Finset.mul_sum]
    _ = ∑ z : Fin B → V × W, ∏ i, F i (restrict z i) (z i) := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [tensor, ← Finset.prod_mul_distrib]
      rfl
    _ ≤ ∏ _i : Fin B, (2 : ℝ) := sum_prod_prefix_le F _ (fun _ => by norm_num) hn row
    _ = _ := by simp

/-- A negative moment weighted by success and an unconstrained positive
moment bound the probability of passing all the tests. -/
theorem conditional_le (hK : IsRowStochastic K) {α : ℝ} (hα : 0 ≤ α)
    (f : V → ℝ) (q : (i : Fin B) → Prefix (fun _ => W) i → V → ℝ)
    (test : (i : Fin B) → Prefix (fun _ => W) i → V → W → Prop)
    (negative : ∀ i h v, (∑ w, if test i h v w then
      K v w * Real.exp (-α * q i h v) else 0) ≤ Real.exp (-α * f v))
    (x : Fin B → V) (t : ℝ) :
    (1 + α) * eventMass (tensor (fun i => K (x i)))
      {y | ∀ i, test i (restrict y i) (x i) (y i)} ≤
    Real.exp (α * t) * (∏ i, Real.exp (-α * f (x i))) +
      α * Real.exp (-t) * frozenMass K q x := by
  let F (i : Fin B) (h : Prefix (fun _ => W) i) (w : W) :=
    if test i h (x i) w then K (x i) w * Real.exp (-α * q i h (x i)) else 0
  have hn (i h w) : 0 ≤ F i h w := by
    dsimp [F]
    split
    · exact mul_nonneg ((hK.row _).nonneg _) (Real.exp_pos _).le
    · exact le_rfl
  have bound := sum_prod_prefix_le F (fun i => Real.exp (-α * f (x i)))
    (fun _ => (Real.exp_pos _).le) hn (fun _ _ => negative _ _ _)
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left bound (Real.exp_pos (α * t)).le) (le_refl _))
  rw [eventMass_def, frozenMass, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  let H := ∀ i, test i (restrict y i) (x i) (y i)
  let z := ∑ i, q i (restrict y i) (x i)
  let μ := tensor (fun i => K (x i)) y
  have hμ : 0 ≤ μ := tensor_nonneg _ (fun i => (hK.row (x i)).nonneg) _
  have pos :
      (∏ i, K (x i) (y i) * Real.exp (q i (restrict y i) (x i))) = μ * Real.exp z := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    rfl
  rw [pos]
  by_cases ok : H
  · have each (i : Fin B) : F i (restrict y i) (y i) =
        K (x i) (y i) * Real.exp (-α * q i (restrict y i) (x i)) := ite_eq_left (ok i)
    have neg : (∏ i, F i (restrict y i) (y i)) = μ * Real.exp (-α * z) := by
      simp_rw [each]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
      rfl
    rw [ite_eq_left (show y ∈ {w | ∀ i, test i (restrict w i) (x i) (w i)} from ok), neg]
    have scalar : 1 + α ≤ Real.exp (α * t + -α * z) + α * Real.exp (-t + z) := by
      linarith only [Real.add_one_le_exp (α*t + -α*z),
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t+z)) hα]
    rw [Real.exp_add, Real.exp_add] at scalar
    change (1 + α) * μ ≤ _
    linarith only [mul_le_mul_of_nonneg_right scalar hμ]
  · rw [ite_eq_right (show y ∉ {w | ∀ i, test i (restrict w i) (x i) (w i)} from ok), mul_zero]
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => hn _ _ _))
      (mul_nonneg (mul_nonneg hα (Real.exp_pos _).le) (mul_nonneg hμ (Real.exp_pos _).le))


/-- The true message is arbitrary given the source. Summing the positive
moment over every message avoids a conditioning cost at each block. -/
theorem aggregate_le {S M : Type*} [Fintype S] [Fintype M] [Fintype V]
    {p : V → ℝ} (hp : IsProbVec p) (hK : IsRowStochastic K)
    (mass : S → ℝ) (hmass : ∀ s, 0 ≤ mass s) (blocks : S → Fin B → V)
    (law : ∀ g : (Fin B → V) → ℝ,
      ∑ s, mass s * g (blocks s) = ∑ x, tensor (fun _ => p) x * g x)
    (enc : S → M)
    {α : ℝ} (hα : 0 ≤ α) (f : V → ℝ)
    (q : M → (i : Fin B) → Prefix (fun _ => W) i → V → ℝ)
    (test : M → (i : Fin B) → Prefix (fun _ => W) i → V → W → Prop)
    (negative : ∀ m i h v, (∑ w, if test m i h v w then
      K v w * Real.exp (-α * q m i h v) else 0) ≤ Real.exp (-α * f v))
    (positive : ∀ m i h, ∑ v, p v * Real.exp (q m i h v) ≤ 2) (t : ℝ) :
    (1 + α) * (∑ s, mass s * eventMass (tensor (fun i => K (blocks s i)))
      {y | ∀ i, test (enc s) i (restrict y i) (blocks s i) (y i)}) ≤
    Real.exp (α * t) * (∑ v, p v * Real.exp (-α * f v))^B +
      α * Real.exp (-t) * ((Fintype.card M : ℝ) * 2^B) := by
  let A (x : Fin B → V) := ∏ i, Real.exp (-α * f (x i))
  let D (x : Fin B → V) := ∑ m, frozenMass K (q m) x
  have hA : ∑ s, mass s * A (blocks s) = (∑ v, p v * Real.exp (-α * f v))^B := by
    rw [law]
    simpa only [A, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      sum_tensor_mul_prod (fun _ : Fin B => p) (fun _ v => Real.exp (-α * f v))
  have hD : ∑ s, mass s * D (blocks s) ≤ (Fintype.card M : ℝ) * 2^B := by
    rw [law]
    simp only [D, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _m : M, (2 : ℝ)^B := Finset.sum_le_sum fun m _ =>
        frozenMass_average_le hp hK (q m) (positive m)
      _ = _ := by simp
  rw [← hA]
  refine le_trans ?_ (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left hD (mul_nonneg hα (Real.exp_pos _).le)))
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have pick : frozenMass K (q (enc s)) (blocks s) ≤ D (blocks s) :=
    Finset.single_le_sum (f := fun m => frozenMass K (q m) (blocks s))
      (fun _ _ => frozenMass_nonneg hK _ _) (Finset.mem_univ (enc s))
  have localBound := (conditional_le hK hα f (q (enc s)) (test (enc s))
    (negative (enc s)) (blocks s) t).trans (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left pick (mul_nonneg hα (Real.exp_pos _).le)))
  rw [mul_left_comm (1+α), mul_left_comm (Real.exp (α*t)), mul_left_comm (α*Real.exp (-t)),
    ← mul_add]
  exact mul_le_mul_of_nonneg_left localBound (hmass s)

end DeadlineMoment

end

end SublogLookahead.Systems.Logging
