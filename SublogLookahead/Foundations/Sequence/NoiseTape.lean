module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Noise tapes

A noise tape of length `n` over a noise space `U` is a tuple `Fin n → U`, one
coordinate per generation step. Its law `tapeLaw μ n` is Mathlib's product
measure `Measure.pi (fun _ => μ)`: independent coordinates, each with law `μ`.

Some developments build tapes as nested pairs `U × (U × (… × PUnit))`, which is
convenient for structural recursion. `NestedTuple U n` is that encoding;
`NestedTuple.equivFin` identifies it with `Fin n → U`, and `nestedTapeLaw μ n`
(the recursive product `μ.prod (nestedTapeLaw μ n)`) is carried to `tapeLaw μ n`
by it (`nestedTapeLaw_map`).
-/

namespace SublogLookahead.Foundations.Sequence

open MeasureTheory ProbabilityTheory

universe u

variable {U : Type*} [MeasurableSpace U]

/-- The law of an iid noise tape of length `n`, each coordinate with law `μ`. -/
noncomputable abbrev tapeLaw (μ : Measure U) (n : ℕ) : Measure (Fin n → U) :=
  Measure.pi fun _ => μ

instance tapeLaw.instIsProbabilityMeasure (μ : Measure U) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (tapeLaw μ n) := by
  unfold tapeLaw; infer_instance

/-- Every coordinate of the tape has law `μ`. -/
theorem tapeLaw_map_eval (μ : Measure U) [IsProbabilityMeasure μ] {n : ℕ} (i : Fin n) :
    (tapeLaw μ n).map (fun u => u i) = μ :=
  (measurePreserving_eval (fun _ : Fin n => μ) i).map_eq

theorem measurePreserving_tape_eval (μ : Measure U) [IsProbabilityMeasure μ] {n : ℕ}
    (i : Fin n) : MeasurePreserving (fun u : Fin n → U => u i) (tapeLaw μ n) μ :=
  measurePreserving_eval (fun _ : Fin n => μ) i

/-- The coordinates of the tape are independent. -/
theorem tapeLaw_iIndepFun (μ : Measure U) [IsProbabilityMeasure μ] (n : ℕ) :
    iIndepFun (fun (i : Fin n) (u : Fin n → U) => u i) (tapeLaw μ n) :=
  iIndepFun_pi (X := fun _ (x : U) => x) fun _ => aemeasurable_id

/-- Box sets have product mass. -/
theorem tapeLaw_pi (μ : Measure U) [SigmaFinite μ] {n : ℕ} (s : Fin n → Set U) :
    tapeLaw μ n (Set.univ.pi s) = ∏ i, μ (s i) :=
  Measure.pi_pi _ s

/-- Splitting off the first coordinate: a tape of length `n+1` is a first
coordinate and an independent tape of length `n`. -/
theorem tapeLaw_succ (μ : Measure U) [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ => U) 0)
      (tapeLaw μ (n+1)) (μ.prod (tapeLaw μ n)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0

/-- Splitting off the last coordinate. -/
theorem tapeLaw_succ_last (μ : Measure U) [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ => U) (Fin.last n))
      (tapeLaw μ (n+1)) (μ.prod (tapeLaw μ n)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (Fin.last n)

/-- A tape of length two is a pair of independent coordinates. -/
theorem tapeLaw_two (μ : Measure U) [SigmaFinite μ] :
    MeasurePreserving MeasurableEquiv.finTwoArrow (tapeLaw μ 2) (μ.prod μ) :=
  measurePreserving_finTwoArrow μ

/-- The last `m` coordinates of a tape of length `k + m` form a tape of
length `m`. -/
theorem tapeLaw_suffix (μ : Measure U) [IsProbabilityMeasure μ] (k m : ℕ) :
    MeasurePreserving (fun x : Fin (k + m) → U => fun i : Fin m => x (Fin.natAdd k i))
      (tapeLaw μ (k + m)) (tapeLaw μ m) := by
  let suffix := fun x : Fin (k + m) → U => fun i : Fin m => x (Fin.natAdd k i)
  have hm : Measurable suffix := Measurable.of_eval fun i => measurable_pi_apply (Fin.natAdd k i)
  refine ⟨hm, Eq.symm <| Measure.pi_eq fun s hs => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have eq : suffix ⁻¹' Set.univ.pi s =
      Set.univ.pi (Fin.append (fun _ : Fin k => Set.univ) s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, suffix]
    constructor
    · intro h i
      cases i using Fin.addCases with
      | left j => simp
      | right j => simpa only [Fin.append_right] using h j
    · intro h i
      simpa only [Fin.append_right] using h (Fin.natAdd k i)
  rw [eq, tapeLaw_pi, Fin.prod_univ_add]
  simp

/-! ### Nested-pair tapes -/

/-- Tuples of length `n` as nested pairs `A × (A × (… × PUnit))`. -/
def NestedTuple (A : Type u) : ℕ → Type u
  | 0 => PUnit
  | n+1 => A × NestedTuple A n

namespace NestedTuple

variable {A : Type u}

instance instMeasurableSpace [MeasurableSpace A] : (n : ℕ) → MeasurableSpace (NestedTuple A n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | n+1 => @Prod.instMeasurableSpace A (NestedTuple A n) _ (instMeasurableSpace n)

instance instFintype [Fintype A] : (n : ℕ) → Fintype (NestedTuple A n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n+1 => @instFintypeProd A (NestedTuple A n) _ (instFintype n)

instance instDecidableEq [DecidableEq A] : (n : ℕ) → DecidableEq (NestedTuple A n)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n+1 => @instDecidableEqProd A (NestedTuple A n) _ (instDecidableEq n)

/-- Read a nested tuple as a function on `Fin n`. -/
def toFin : {n : ℕ} → NestedTuple A n → Fin n → A
  | 0, _ => Fin.elim0
  | _+1, (a, w) => Fin.cons a (toFin w)

/-- Store a function on `Fin n` as a nested tuple. -/
def ofFin : (n : ℕ) → (Fin n → A) → NestedTuple A n
  | 0, _ => PUnit.unit
  | n+1, x => (x 0, ofFin n (Fin.tail x))

@[simp] theorem toFin_ofFin : (n : ℕ) → (x : Fin n → A) → toFin (ofFin n x) = x
  | 0, x => funext fun i => i.elim0
  | n+1, x => by simp [ofFin, toFin, toFin_ofFin n]

@[simp] theorem ofFin_toFin : (n : ℕ) → (w : NestedTuple A n) → ofFin n (toFin w) = w
  | 0, PUnit.unit => rfl
  | n+1, (a, w) => by
    change ((Fin.cons a (toFin w) : Fin (n+1) → A) 0, ofFin n (Fin.tail (Fin.cons a (toFin w) : Fin (n+1) → A))) =
      ((a, w) : A × NestedTuple A n)
    simp [ofFin_toFin n w]

/-- Nested tuples and functions on `Fin n` are the same thing. -/
def equivFin (n : ℕ) : NestedTuple A n ≃ (Fin n → A) where
  toFun := toFin
  invFun := ofFin n
  left_inv := ofFin_toFin n
  right_inv := toFin_ofFin n

theorem measurable_toFin [MeasurableSpace A] : (n : ℕ) →
    Measurable (toFin : NestedTuple A n → Fin n → A)
  | 0 => measurable_const' fun _ _ => funext fun i => i.elim0
  | n+1 => by
    have ih := measurable_toFin n
    change Measurable (fun p : A × NestedTuple A n => (Fin.cons p.1 (toFin p.2) : Fin (n+1) → A))
    refine measurable_pi_iff.mpr fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using measurable_fst
    · simp only [Fin.cons_succ]
      exact (measurable_pi_apply j).comp (ih.comp measurable_snd)

theorem measurable_ofFin [MeasurableSpace A] : (n : ℕ) →
    Measurable (ofFin n : (Fin n → A) → NestedTuple A n)
  | 0 => measurable_const
  | n+1 => by
    have ih := measurable_ofFin n
    change Measurable (fun x : Fin (n+1) → A => ((x 0, ofFin n (Fin.tail x)) : A × NestedTuple A n))
    exact (measurable_pi_apply 0).prodMk (ih.comp (measurable_pi_iff.mpr fun (i : Fin n) =>
      measurable_pi_apply i.succ))

/-- The measurable identification of nested tuples with functions on `Fin n`. -/
def measurableEquivFin [MeasurableSpace A] (n : ℕ) : NestedTuple A n ≃ᵐ (Fin n → A) where
  toEquiv := equivFin n
  measurable_toFun := measurable_toFin n
  measurable_invFun := measurable_ofFin n

end NestedTuple

/-- The iid law of a nested-pair tape, built recursively as a product. -/
noncomputable def nestedTapeLaw (μ : Measure U) : (n : ℕ) → Measure (NestedTuple U n)
  | 0 => Measure.dirac PUnit.unit
  | n+1 => μ.prod (nestedTapeLaw μ n)

instance nestedTapeLaw.instIsProbabilityMeasure (μ : Measure U) [IsProbabilityMeasure μ] :
    (n : ℕ) → IsProbabilityMeasure (nestedTapeLaw μ n)
  | 0 => Measure.dirac.isProbabilityMeasure
  | n+1 => by
    have := nestedTapeLaw.instIsProbabilityMeasure μ n
    exact (inferInstance : IsProbabilityMeasure (μ.prod (nestedTapeLaw μ n)))

/-- The nested-pair tape law is the iid tape law, read through `NestedTuple.toFin`. -/
theorem nestedTapeLaw_measurePreserving (μ : Measure U) [IsProbabilityMeasure μ] :
    (n : ℕ) → MeasurePreserving (NestedTuple.toFin (A := U) (n := n)) (nestedTapeLaw μ n)
      (tapeLaw μ n)
  | 0 => by
    refine ⟨NestedTuple.measurable_toFin 0, ?_⟩
    have : IsProbabilityMeasure ((nestedTapeLaw μ 0).map (NestedTuple.toFin (n := 0))) :=
      (Measure.isProbabilityMeasure_map_iff (NestedTuple.measurable_toFin 0).aemeasurable).mpr
        inferInstance
    ext s hs
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · obtain rfl : s = Set.univ := Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
      simp
  | n+1 => by
    have ih := nestedTapeLaw_measurePreserving μ n
    have split := (tapeLaw_succ μ n).symm
    have step : MeasurePreserving (fun p : U × NestedTuple U n => (p.1, NestedTuple.toFin p.2))
        (μ.prod (nestedTapeLaw μ n)) (μ.prod (tapeLaw μ n)) :=
      (MeasurePreserving.id μ).prod ih
    have hf : (NestedTuple.toFin : NestedTuple U (n+1) → Fin (n+1) → U) =
        (MeasurableEquiv.piFinSuccAbove (fun _ => U) 0).symm ∘
          (fun p : U × NestedTuple U n => (p.1, NestedTuple.toFin p.2)) := by
      funext ⟨a, w⟩
      simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
      change (Fin.cons a (NestedTuple.toFin w) : Fin (n+1) → U) = _
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [hf]
    exact split.comp step

theorem nestedTapeLaw_map (μ : Measure U) [IsProbabilityMeasure μ] (n : ℕ) :
    (nestedTapeLaw μ n).map NestedTuple.toFin = tapeLaw μ n :=
  (nestedTapeLaw_measurePreserving μ n).map_eq

end SublogLookahead.Foundations.Sequence
