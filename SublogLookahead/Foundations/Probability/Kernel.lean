module

public import SublogLookahead.Foundations.Probability.Bridges
public import Mathlib.Probability.Kernel.Basic

/-! # Row-stochastic tables as Mathlib Markov kernels

A table `K : β → α → ℝ` over a finite `α` whose rows are probability vectors
(`IsRowStochastic K`) is a Markov kernel from `β` to `α`. This file builds that
kernel once, for every structure that carries such a table.

* `IsRowStochastic.toKernel h : Kernel β α`: row `b` read as the probability
  measure `toMeasure (K b)`. It needs a countable source with measurable
  singletons, so that every function out of `β` is measurable.
* `IsRowStochastic.isMarkovKernel_toKernel`: it is a Markov kernel.
* `IsRowStochastic.toKernel_real_singleton`: its atoms are the table entries,
  `(h.toKernel b).real {a} = K b a`; `IsRowStochastic.toKernel_real` gives the
  mass of any event as `eventMass (K b) s`.

A structure with a field `stochastic : IsRowStochastic table` gets its kernel as
`E.stochastic.toKernel`.
-/

@[expose] public section

namespace SublogLookahead.Foundations.Probability

open MeasureTheory ProbabilityTheory

variable {β α : Type*} [Fintype α] [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
  [MeasurableSpace α] {K : β → α → ℝ}

/-- The Mathlib kernel of a row-stochastic table: row `b` is the probability measure
`toMeasure (K b)` with atoms `K b a`. -/
noncomputable def IsRowStochastic.toKernel (h : IsRowStochastic K) : Kernel β α :=
  Kernel.ofFunOfCountable fun b => toMeasure (K b) (h.row b)

theorem IsRowStochastic.toKernel_apply (h : IsRowStochastic K) (b : β) :
    h.toKernel b = toMeasure (K b) (h.row b) := rfl

instance IsRowStochastic.isMarkovKernel_toKernel (h : IsRowStochastic K) :
    IsMarkovKernel h.toKernel :=
  ⟨fun b => by rw [IsRowStochastic.toKernel_apply]; infer_instance⟩

variable [MeasurableSingletonClass α]

/-- The atoms of the kernel are the entries of the table. -/
@[simp] theorem IsRowStochastic.toKernel_real_singleton (h : IsRowStochastic K) (b : β) (a : α) :
    (h.toKernel b).real {a} = K b a := by
  rw [IsRowStochastic.toKernel_apply, toMeasure_real_singleton]

/-- The kernel gives an event the `eventMass` of the row. -/
theorem IsRowStochastic.toKernel_real (h : IsRowStochastic K) (b : β) (s : Set α) :
    (h.toKernel b).real s = eventMass (K b) s := by
  rw [IsRowStochastic.toKernel_apply, toMeasure_real]

end SublogLookahead.Foundations.Probability
