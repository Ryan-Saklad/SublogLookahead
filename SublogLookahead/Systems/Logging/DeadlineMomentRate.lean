module

public import SublogLookahead.Systems.Logging.DeadlineMoment

@[expose] public section

/-! From a score with a bounded range to a strong converse exponent. -/

namespace SublogLookahead.Systems.Logging

open Foundations.Execution (Prefix restrict)
open Foundations.Probability
open scoped Classical

noncomputable section

namespace DeadlineMoment

variable {V W : Type*} [Fintype V] [Fintype W] {p : V → ℝ} {K : V → W → ℝ}

/-- A score in [0,C] has negative exponential moment controlled by its mean
with a quadratic penalty uniform in the number of outcomes. -/
theorem negativeMoment_le (hp : IsProbVec p) {α C : ℝ} (hα : 0 ≤ α)
    (f : V → ℝ) (range : ∀ v, f v ∈ Set.Icc 0 C) :
    ∑ v, p v * Real.exp (-α * f v) ≤
      Real.exp (-α * ((∑ v, p v * f v) - α * C^2 / 2)) := by
  calc
    _ ≤ ∑ v, (p v * (1 + (α*C)^2 / 2) - α * (p v * f v)) := by
      refine Finset.sum_le_sum fun v _ => ?_
      have lo := mul_nonneg hα (range v).1
      have hi := mul_le_mul_of_nonneg_left (range v).2 hα
      have each : Real.exp (-α * f v) ≤ 1 + (α*C)^2 / 2 - α*f v := by
        rw [neg_mul]
        linarith only [exp_neg_le_one_sub_add_sq_div_two lo,
          pow_le_pow_left₀ lo hi 2]
      linarith only [mul_le_mul_of_nonneg_left each (hp.nonneg v)]
    _ = -α * ((∑ v, p v * f v) - α * C^2 / 2) + 1 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp.sum_eq_one]
      ring
    _ ≤ _ := Real.add_one_le_exp _

/-- Balance the two exponential moments at a threshold where their exponents
agree. The first moment has weight one and the second has weight α. -/
theorem balance {α a σ m H : ℝ} {B : ℕ} (hα : 0 ≤ α)
    (ha : 0 ≤ a) (hm : 0 < m) (mgf : a ≤ Real.exp (-α * H))
    (bound : ∀ t : ℝ, (1+α) * σ ≤
      Real.exp (α*t) * a^B + α * Real.exp (-t) * (m * 2^B)) :
    σ ≤ Real.exp (α / (1+α) * (Real.log m + B * Real.log 2 - B * H)) := by
  let r := α / (1+α) * (Real.log m + B * Real.log 2 - B * H)
  let t := Real.log m + B * Real.log 2 - r
  have pos : 0 < 1 + α := by positivity
  have first : Real.exp (α*t) * a^B ≤ Real.exp r := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha mgf B)
      (Real.exp_pos (α*t)).le).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply le_of_eq
    congr 1
    dsimp [t, r]
    field_simp
    ring
  have second : α * Real.exp (-t) * (m * 2^B) = α * Real.exp r := by
    have equal : -t + (Real.log m + B * Real.log 2) = r := by dsimp [t]; ring
    have h := congrArg Real.exp equal
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log hm,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    rw [mul_assoc, h]
  apply (mul_le_mul_iff_right₀ pos).mp
  exact (bound t).trans (by rw [second, add_mul, one_mul]; exact add_le_add first le_rfl)

/-- An active source letter receives its full score only when its test has
small error under the unmodified channel row. -/
def activeScore (K : V → W → ℝ) (ρ : ℝ) (f : V → ℝ) (test : V → W → Prop) (v : V) : ℝ :=
  if eventMass (K v) {w | ¬test v w} < ρ then f v else 0

omit [Fintype V] in
/-- A block with large error pays the exponential penalty through the
probability of passing. A block with small error pays it through the score. -/
theorem activeScore_negative (hK : IsRowStochastic K)
    {α ρ : ℝ} (f : V → ℝ) (test : V → W → Prop) (v : V) (small : α * f v ≤ ρ) :
    (∑ w, if test v w then K v w * Real.exp (-α * activeScore K ρ f test v)
      else 0) ≤ Real.exp (-α * f v) := by
  let A := {w | test v w}
  have equal : (∑ w, if test v w then
      K v w * Real.exp (-α * activeScore K ρ f test v) else 0) =
      eventMass (K v) A * Real.exp (-α * activeScore K ρ f test v) := by
    rw [eventMass_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : test v w <;> simp [A, h]
  rw [equal]
  unfold activeScore
  split
  · exact mul_le_of_le_one_left (Real.exp_pos _).le (eventMass_le_one (hK.row v) A)
  · rename_i no
    have bad : ρ ≤ eventMass (K v) Aᶜ := le_of_not_gt no
    rw [eventMass_compl_eq (hK.row v)] at bad
    rw [mul_zero, Real.exp_zero, mul_one]
    linarith only [bad, small, Real.add_one_le_exp (-α * f v)]

/-- The active letters cost at most one by hypothesis and the remaining
letters cost at most the original source mass. -/
theorem activeScore_positive (hp : IsProbVec p) (K : V → W → ℝ)
    (ρ : ℝ) (f : V → ℝ) (test : V → W → Prop)
    (pack : ∀ A : Finset V, (∀ v ∈ A, eventMass (K v) {w | ¬test v w} < ρ) →
      ∑ v ∈ A, p v * Real.exp (f v) ≤ 1) :
    ∑ v, p v * Real.exp (activeScore K ρ f test v) ≤ 2 := by
  let good (v : V) := eventMass (K v) {w | ¬test v w} < ρ
  let A := Finset.univ.filter good
  have size : ∑ v ∈ A, p v * Real.exp (f v) ≤ 1 :=
    pack A fun v h => (Finset.mem_filter.mp h).2
  calc
    _ ≤ ∑ v, ((if good v then p v * Real.exp (f v) else 0) + p v) := by
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases h : good v
      · rw [ite_eq_left h, activeScore, ite_eq_left h]
        exact le_add_of_nonneg_right (hp.nonneg v)
      · rw [ite_eq_right h, activeScore, ite_eq_right h, Real.exp_zero, mul_one, zero_add]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, hp.sum_eq_one]
      linarith only [size]

end DeadlineMoment

end

end SublogLookahead.Systems.Logging
