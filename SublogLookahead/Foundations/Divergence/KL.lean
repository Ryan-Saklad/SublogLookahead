module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Tactic
public import SublogLookahead.Foundations.Probability.Vector

@[expose] public section

/-! # Kullback–Leibler and Rényi divergence of finite weight vectors

`kl p q = ∑ i, p i * log (p i / q i)` is the Kullback–Leibler divergence in nats of
finite weight vectors. `renyi a p q = log (∑ i, p i * exp ((a - 1) * log (p i / q i))) / (a - 1)`
is the Rényi divergence of order `a`; when every `p i` and `q i` is positive the
summand is `p i ^ a * q i ^ (1 - a)`.

Both are stated for arbitrary real vectors, and the lemmas carry the hypotheses they
use. Coordinates with `p i = 0` contribute zero to `kl`. Where `p i > 0 = q i` the
real-valued formula reads `log 0 = 0` and no longer equals the extended-real divergence,
so the comparison with Mathlib's `InformationTheory.klDiv` (`klDiv_eq_ofReal_kl`) assumes
absolute continuity.

Mathlib's `klDiv μ ν` is the measure-level divergence with values in `ℝ≥0∞`; use it for
laws that are not finitely supported. -/

namespace SublogLookahead.Foundations.Divergence

open Real MeasureTheory
open scoped ENNReal

noncomputable section

/-- On a finite discrete alphabet, absolute continuity of a finite measure implies finite KL. -/
theorem klDiv_ne_top_of_finite_alphabet {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] {μ ν : Measure α} [IsFiniteMeasure μ] (h : μ ≪ ν) :
    InformationTheory.klDiv μ ν ≠ ∞ :=
  InformationTheory.klDiv_ne_top h Integrable.of_finite

variable {α : Type*} [Fintype α]

/-- Kullback–Leibler divergence in nats: `KL(p ‖ q) = ∑ i, p i * log (p i / q i)`. -/
def kl (p q : α → ℝ) : ℝ := ∑ i, p i * log (p i / q i)

/-- Rényi divergence of order `a ≠ 1`:
`log (∑ i, p i * exp ((a - 1) * log (p i / q i))) / (a - 1)`. -/
def renyi (a : ℝ) (p q : α → ℝ) : ℝ :=
  log (∑ i, p i * exp ((a - 1) * log (p i / q i))) / (a - 1)

theorem kl_self (p : α → ℝ) : kl p p = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases eq_or_ne (p i) 0 with h | h
  · simp [h]
  · simp [div_self h]

/-- Gibbs' inequality in the form `KL(p ‖ q) ≥ ∑ p - ∑ q`, for nonnegative vectors with
`q i = 0 → p i = 0`. -/
theorem sum_sub_sum_le_kl {p q : α → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpq : ∀ i, q i = 0 → p i = 0) : (∑ i, p i) - ∑ i, q i ≤ kl p q := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (hp i).eq_or_lt with h0 | hpos
  · simp [← h0, hq i]
  · have hqpos : 0 < q i := (hq i).lt_of_ne fun h => hpos.ne' (hpq i h.symm)
    have h := log_le_sub_one_of_pos (div_pos hqpos hpos)
    rw [log_div hqpos.ne' hpos.ne'] at h
    rw [log_div hpos.ne' hqpos.ne']
    have := mul_le_mul_of_nonneg_left h hpos.le
    rw [mul_sub (p i) (q i / p i), mul_div_cancel₀ _ hpos.ne'] at this
    nlinarith

/-- Gibbs' inequality: the KL divergence of probability vectors is nonnegative. -/
theorem kl_nonneg {p q : α → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpq : ∀ i, q i = 0 → p i = 0) (mass : ∑ i, q i ≤ ∑ i, p i) : 0 ≤ kl p q :=
  (sub_nonneg.mpr mass).trans (sum_sub_sum_le_kl hp hq hpq)

section ProbVec

variable {A : Type*} [Fintype A]

open SublogLookahead.Foundations.Probability (IsProbVec) in
/-- `KL(x ‖ q) ≥ 0` for two probability vectors with `x` charged only where `q` is. -/
theorem kl_nonneg_of_isProbVec {x q : A → ℝ} (hx : IsProbVec x) (hq : IsProbVec q)
    (support : ∀ i, q i = 0 → x i = 0) : 0 ≤ kl x q :=
  kl_nonneg hx.nonneg hq.nonneg support (by rw [hx.sum_eq_one, hq.sum_eq_one])

end ProbVec

section Measure

variable [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Fintype α] in
/-- At a measurable singleton of positive reference mass, the Radon–Nikodym derivative
is the ratio of masses. -/
theorem rnDeriv_toReal_of_ne_zero (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≪ ν) {x : α} (hx : ν {x} ≠ 0) :
    (μ.rnDeriv ν x).toReal = μ.real {x} / ν.real {x} := by
  have key := Measure.setLIntegral_rnDeriv h {x}
  rw [lintegral_singleton] at key
  have hν : ν {x} ≠ ∞ := measure_ne_top ν _
  have hd : μ.rnDeriv ν x = μ {x} / ν {x} := by
    rw [← key, ENNReal.mul_div_cancel_right hx hν]
  rw [hd, ENNReal.toReal_div, measureReal_def, measureReal_def]

/-- Bridge to Mathlib: for probability measures on a finite type with `μ ≪ ν`, Mathlib's
`klDiv μ ν` is the finite `kl` of the atom masses. -/
theorem klDiv_eq_ofReal_kl (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : μ ≪ ν) :
    InformationTheory.klDiv μ ν = ENNReal.ofReal (kl (fun a => μ.real {a}) (fun a => ν.real {a})) := by
  rw [InformationTheory.klDiv_of_ac_of_integrable h (Integrable.of_finite), probReal_univ,
    probReal_univ, add_sub_cancel_right, integral_fintype Integrable.of_finite]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul, llr_def]
  by_cases hx : μ {x} = 0
  · simp [measureReal_def, hx]
  · have hν : ν {x} ≠ 0 := fun h0 => hx (h h0)
    simp only
    rw [rnDeriv_toReal_of_ne_zero μ ν h hν]

end Measure

end

end SublogLookahead.Foundations.Divergence
