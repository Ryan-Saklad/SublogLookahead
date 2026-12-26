module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic
public import SublogLookahead.Foundations.Divergence.Entropy
import SublogLookahead.Foundations.Divergence.EntropyPush
import SublogLookahead.Foundations.Probability.AtomMass
public import SublogLookahead.Foundations.Decision.Expectation

@[expose] public section

/-! Expected self-information for finite product laws. Alphabets can depend on
the observed side information, so only answers actually possible on each fiber
need codewords. All logarithms in the rates use base two. -/
namespace SublogLookahead.InformationTheory.SourceCoding

open MeasureTheory Finset Filter
open scoped BigOperators Topology

noncomputable section


variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Shannon entropy in bits of the atom masses of `P`: the shared
`Foundations.Divergence.entropyBits` read on `a ↦ P.real {a}`. -/
abbrev bits (P : Measure A) : ℝ := Foundations.Divergence.entropyBits (fun a => P.real {a})

omit [MeasurableSingletonClass A] in
theorem bits_def (P : Measure A) : bits P = - ∑ a, P.real {a} * Real.logb 2 (P.real {a}) := rfl

variable {E : I → Type*} [∀ i, Fintype (E i)] [∀ i, MeasurableSpace (E i)]
  [∀ i, MeasurableSingletonClass (E i)]

/-- The entropy of an independent product is the sum of the entropies, with no condition on
the atoms (`0 log 0 = 0`): the measure form of `Foundations.Divergence.entropy_tensor`. -/
theorem bits_pi (Q : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (Q i)] :
    bits (Measure.pi Q) = ∑ i, bits (Q i) := by
  classical
  have value : (fun z : ∀ i, E i => (Measure.pi Q).real {z}) =
      Foundations.Probability.tensor (fun i a => (Q i).real {a}) := by
    funext z
    simp [Foundations.Probability.tensor, measureReal_def, Measure.pi_singleton,
      ENNReal.toReal_prod]
  have norm (i : I) : ∑ a, (Q i).real {a} = 1 := by
    rw [Foundations.Probability.sum_measureReal_singleton_univ, probReal_univ]
  simp only [bits, Foundations.Divergence.entropyBits_eq_entropy_div_log_two]
  rw [value, Foundations.Divergence.entropy_tensor _ norm, Finset.sum_div]

section Maps

variable {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]

/-- The bits of an image measure are the bits of the pushed atom vector
(`Foundations.Probability.measureReal_map_singleton_eq_pushMass`). -/
theorem bits_map_eq_entropyBits_pushMass [DecidableEq B] (P : Measure A) [IsFiniteMeasure P]
    (f : A → B) :
    bits (P.map f) =
      Foundations.Divergence.entropyBits (Foundations.Probability.pushMass f fun a => P.real {a}) := by
  rw [bits, Foundations.Probability.measureReal_map_singleton_eq_pushMass]

/-- A deterministic map cannot increase the bits of a finite law. -/
theorem bits_map_le (P : Measure A) [IsFiniteMeasure P] (f : A → B) :
    bits (P.map f) ≤ bits P := by
  classical
  rw [bits_map_eq_entropyBits_pushMass]
  exact Foundations.Divergence.entropyBits_pushMass_le f fun _ => measureReal_nonneg

/-- A map preserves the bits of a finite law exactly when it is injective on the atoms of
positive mass (`Foundations.Divergence.entropy_pushMass_eq_iff`). -/
theorem bits_map_eq_iff (P : Measure A) [IsFiniteMeasure P] (f : A → B) :
    bits (P.map f) = bits P ↔ Set.InjOn f {a | 0 < P.real {a}} := by
  classical
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [bits_map_eq_entropyBits_pushMass, bits, Foundations.Divergence.entropyBits_eq_entropy_div_log_two,
    Foundations.Divergence.entropyBits_eq_entropy_div_log_two, div_left_inj₀ hl]
  exact Foundations.Divergence.entropy_pushMass_eq_iff f fun _ => measureReal_nonneg

/-- An injective map preserves the bits of a finite law. -/
theorem bits_map_of_injective (P : Measure A) [IsFiniteMeasure P] {f : A → B}
    (hf : Function.Injective f) : bits (P.map f) = bits P :=
  (bits_map_eq_iff P f).2 hf.injOn

/-- The bits of an independent pair of probability laws add
(`Foundations.Divergence.entropy_prod` on the atom vectors). -/
theorem bits_prod (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : bits (μ.prod ν) = bits μ + bits ν := by
  have atom : (fun z : A × B => (μ.prod ν).real {z}) = fun z => μ.real {z.1} * ν.real {z.2} := by
    funext ⟨a, b⟩
    rw [measureReal_def, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  have hμ : ∑ a, μ.real {a} = 1 := by
    rw [Foundations.Probability.sum_measureReal_singleton_univ, probReal_univ]
  have hν : ∑ b, ν.real {b} = 1 := by
    rw [Foundations.Probability.sum_measureReal_singleton_univ, probReal_univ]
  simp only [bits, Foundations.Divergence.entropyBits_eq_entropy_div_log_two]
  rw [atom, Foundations.Divergence.entropy_prod (fun a => μ.real {a}) (fun b => ν.real {b}), hμ, hν, one_mul, one_mul, add_div]

end Maps

/-- The observed trajectory has law P; Q x is the law of the counterfactual
answer vector on the fiber of x. Integrating the product-fiber entropy over
iid trajectories gives exactly N times the single-unit conditional entropy. -/
theorem iid_conditional_bits {Z : A → Type*} [∀ x, Fintype (Z x)]
    [∀ x, MeasurableSpace (Z x)] [∀ x, MeasurableSingletonClass (Z x)]
    (P : Measure A) [IsProbabilityMeasure P] (Q : ∀ x, Measure (Z x))
    [∀ x, IsProbabilityMeasure (Q x)] (N : ℕ) :
    _root_.SublogLookahead.Foundations.Decision.mean (Measure.pi fun _ : Fin N => P)
      (fun xs => bits (Measure.pi fun i => Q (xs i))) =
    (N : ℝ) * _root_.SublogLookahead.Foundations.Decision.mean P (fun x => bits (Q x)) := by
  simp_rw [bits_pi]
  rw [_root_.SublogLookahead.Foundations.Decision.mean_pi_sum (fun _ : Fin N => P) (fun _ x => bits (Q x))]
  simp

end
end SublogLookahead.InformationTheory.SourceCoding
