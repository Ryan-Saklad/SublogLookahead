module

public import SublogLookahead.Foundations.Probability.Coupling
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Basic

@[expose] public section

/-! # Event mass of a measure's atoms

On a finite type with measurable singletons, a σ-finite measure is determined by its atom
masses: the event mass of the atom vector `fun a => μ.real {a}` on any set `s` is `μ.real s`
(`eventMass_measureReal_singleton`), and the atoms of a pushed-forward measure are the pushed
atom masses (`measureReal_map_singleton`, `pushMass` of the atom vector). `toMeasure_real` in
`SublogLookahead.Foundations.Probability.Bridges` is the converse direction, from a probability
vector to its measure. -/

namespace SublogLookahead.Foundations.Probability

open MeasureTheory

/-- The event mass of the atom masses of a σ-finite measure on a finite type is the measure
of the event. -/
theorem eventMass_measureReal_singleton {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) [SigmaFinite μ] (s : Set A) :
    eventMass (fun a => μ.real {a}) s = μ.real s := by
  classical
  rw [eventMass_def, ← Finset.sum_filter, sum_measureReal_singleton]
  congr 1
  ext a
  simp

/-- The atom masses of a σ-finite measure on a finite type sum to its total mass. -/
theorem sum_measureReal_singleton_univ {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) [SigmaFinite μ] :
    ∑ a, μ.real {a} = μ.real Set.univ := by
  rw [sum_measureReal_singleton, Finset.coe_univ]

/-- The atom masses of the image of a σ-finite measure on a finite type are the pushed atom
masses: `(μ.map f) {b} = pushMass f (a ↦ μ {a}) b`. -/
theorem measureReal_map_singleton {A B : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [DecidableEq B] (μ : Measure A) [SigmaFinite μ] (f : A → B) (b : B) :
    (μ.map f).real {b} = pushMass f (fun a => μ.real {a}) b := by
  classical
  rw [map_measureReal_apply (measurable_of_finite f) (measurableSet_singleton b),
    ← eventMass_measureReal_singleton μ, eventMass_def, pushMass]
  simp

/-- The atom vector of the image of a σ-finite measure on a finite type is the pushed atom
vector. -/
theorem measureReal_map_singleton_eq_pushMass {A B : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [DecidableEq B] (μ : Measure A) [SigmaFinite μ] (f : A → B) :
    (fun b => (μ.map f).real {b}) = pushMass f (fun a => μ.real {a}) :=
  funext (measureReal_map_singleton μ f)

end SublogLookahead.Foundations.Probability
