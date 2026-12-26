module

public import SublogLookahead.Foundations.Probability.Bridges
public import SublogLookahead.Foundations.Probability.Product
public import SublogLookahead.Foundations.Sequence.NoiseTape

@[expose] public section

/-! # Product vectors and product measures (general finite coordinates) -/

namespace SublogLookahead.Foundations.Probability

open MeasureTheory ProbabilityTheory

noncomputable section

section Pi

variable {I : Type*} [Fintype I] {V : I → Type*} [∀ i, MeasurableSpace (V i)]

/-- The atoms of a finite product measure are the products of the coordinate
atoms. -/
theorem measureReal_pi_singleton (μ : ∀ i, Measure (V i)) [∀ i, SigmaFinite (μ i)]
    (x : ∀ i, V i) :
    (Measure.pi μ).real {x} = tensor (fun i a => (μ i).real {a}) x := by
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, tensor]

/-- The measure of a product of probability vectors is the product of their
measures. -/
theorem toMeasure_tensor [DecidableEq I] [∀ i, Fintype (V i)]
    [∀ i, MeasurableSingletonClass (V i)] {p : (i : I) → V i → ℝ}
    (hp : ∀ i, IsProbVec (p i)) :
    toMeasure (tensor p) (isProbVec_tensor hp) = Measure.pi fun i => toMeasure (p i) (hp i) := by
  refine Measure.ext_of_singleton fun x => ?_
  rw [toMeasure_apply_singleton, Measure.pi_singleton, tensor,
    ENNReal.ofReal_prod_of_nonneg fun i _ => (hp i).nonneg (x i)]
  exact Finset.prod_congr rfl fun i _ => (toMeasure_apply_singleton (hp i) (x i)).symm

end Pi

section Tape

variable {U : Type*} [MeasurableSpace U]

/-- The atoms of an iid noise tape are the iid products of the atoms of one
coordinate. -/
theorem measureReal_tapeLaw_singleton (μ : Measure U) [SigmaFinite μ] {n : ℕ}
    (x : Fin n → U) :
    (Foundations.Sequence.tapeLaw μ n).real {x} = tensor (fun _ a => μ.real {a}) x :=
  measureReal_pi_singleton (fun _ => μ) x

end Tape

end

end SublogLookahead.Foundations.Probability
