module

public import SublogLookahead.Foundations.Sequence.NoiseTape
public import SublogLookahead.InformationTheory.SourceCoding.SideInfoFixedLength

@[expose] public section

/-! Finite codebooks whose entries cover a word coordinate by coordinate. -/

namespace SublogLookahead.InformationTheory.SourceCoding

open MeasureTheory Finset
open Foundations.Sequence (tapeLaw)
open Foundations.Probability (eventMass_def)

/-- There is a deterministic codebook with uncovered mass at most the average
uncovered mass of independently sampled product templates. -/
theorem exists_product_cover_codebook {A J : Type*}
    [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace J] [MeasurableSingletonClass J] {n : ℕ}
    (P : Measure (Fin n → A)) [IsProbabilityMeasure P] (Q : Measure J) [IsProbabilityMeasure Q]
    (covers : A → J → Prop) (m : ℕ) :
    ∃ book : Fin m → Fin n → J,
      P.real {w | ¬ ∃ c, ∀ i, covers (w i) (book c i)} ≤
      ∑ w : Fin n → A, P.real {w} * (1 - ∏ i, Q.real {j | covers (w i) j})^m := by
  classical
  let μ := tapeLaw Q n
  let ν := tapeLaw μ m
  let hit (w : Fin n → A) : Set (Fin n → J) := {v | ∀ i, covers (w i) (v i)}
  let miss (w : Fin n → A) (book : Fin m → Fin n → J) : Prop := ¬ ∃ c, book c ∈ hit w
  let err (book : Fin m → Fin n → J) := P.real {w | miss w book}
  have hitMass (w : Fin n → A) : μ.real (hit w) = ∏ i, Q.real {j | covers (w i) j} := by
    have box : hit w = Set.univ.pi (fun i => {j | covers (w i) j}) := by
      ext v
      simp [hit]
    change (Measure.pi (fun _ : Fin n => Q)).real (hit w) = _
    rw [box, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  have missMass (w : Fin n → A) :
      ν.real {book | miss w book} = (1 - ∏ i, Q.real {j | covers (w i) j})^m := by
    have box : {book | miss w book} = Set.univ.pi (fun _ : Fin m => (hit w)ᶜ) := by
      ext book
      simp [miss, not_exists]
    change (Measure.pi (fun _ : Fin m => μ)).real {book | miss w book} = _
    rw [box, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    simp only [← measureReal_def, prod_const, card_univ, Fintype.card_fin]
    rw [measureReal_compl (Set.toFinite (hit w)).measurableSet, probReal_univ, hitMass]
  have errSum (book : Fin m → Fin n → J) :
      err book = ∑ w : Fin n → A, if miss w book then P.real {w} else 0 := by
    change P.real {w | miss w book} = _
    rw [← mass_atoms_eq P {w | miss w book}, eventMass_def]
    rfl
  have missSum (w : Fin n → A) :
      (1 - ∏ i, Q.real {j | covers (w i) j})^m =
        ∑ book : Fin m → Fin n → J, if miss w book then ν.real {book} else 0 := by
    rw [← missMass, ← mass_atoms_eq ν {book | miss w book}, eventMass_def]
    rfl
  have exchange :
      (∑ book, ν.real {book} * err book) =
      ∑ w : Fin n → A, P.real {w} * (1 - ∏ i, Q.real {j | covers (w i) j})^m := by
    simp_rw [errSum, missSum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun book _ => ?_
    by_cases h : miss w book <;> simp [h, mul_comm]
  have : Nonempty J := nonempty_of_isProbabilityMeasure Q
  obtain ⟨book, least⟩ := Finite.exists_min err
  refine ⟨book, ?_⟩
  calc
    err book = ∑ b, ν.real {b} * err book := by
      rw [← Finset.sum_mul, sum_measureReal_singleton, Finset.coe_univ, probReal_univ, one_mul]
    _ ≤ ∑ b, ν.real {b} * err b := by
      exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (least b) measureReal_nonneg
    _ = _ := exchange

end SublogLookahead.InformationTheory.SourceCoding
