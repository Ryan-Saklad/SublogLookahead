module

public import SublogLookahead.Foundations.Probability.Bridges
public import SublogLookahead.Foundations.Sequence.NoiseTape
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Finite template covers by independent sampling. -/

namespace SublogLookahead.InformationTheory.SourceCoding

open MeasureTheory Finset
open Foundations.Probability
open Foundations.Sequence (tapeLaw)

/-- A finite family of events of mass at least `ρ` can be hit simultaneously by
a list of independent templates. The list size depends logarithmically on the
number of events. -/
theorem exists_finite_template_cover {A J : Type*} [Fintype A] [Nonempty A] [Fintype J]
    [MeasurableSpace J] [MeasurableSingletonClass J] (Q : Measure J) [IsProbabilityMeasure Q]
    (covers : A → J → Prop) {ρ : ℝ} (hρ : 0 < ρ)
    (hit : ∀ a, ρ ≤ Q.real {j | covers a j}) :
    ∃ book : Fin ⌈(1+Real.log (Fintype.card A))/ρ⌉₊ → J,
      ∀ a, ∃ i, covers a (book i) := by
  classical
  let m := ⌈(1+Real.log (Fintype.card A))/ρ⌉₊
  let μ := tapeLaw Q m
  let missed (a : A) : Set (Fin m → J) := {book | ¬ ∃ i, covers a (book i)}
  have mass (a : A) : μ.real (missed a) = (1 - Q.real {j | covers a j})^m := by
    have box : missed a = Set.univ.pi (fun _ : Fin m => ({j | covers a j} : Set J)ᶜ) := by
      ext book
      simp [missed, not_exists]
    change (Measure.pi (fun _ : Fin m => Q)).real (missed a) = _
    rw [box, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    simp only [← measureReal_def, prod_const, card_univ, Fintype.card_fin]
    rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
  have card_pos : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have m_bound : 1+Real.log (Fintype.card A) ≤ (m:ℝ)*ρ :=
    (div_le_iff₀ hρ).1 (Nat.le_ceil _)
  have small (a : A) : μ.real (missed a) ≤ Real.exp (-1) / (Fintype.card A : ℝ) := by
    have base : 0 ≤ 1 - Q.real {j | covers a j} := sub_nonneg.mpr measureReal_le_one
    have upper : 1 - Q.real {j | covers a j} ≤ Real.exp (-ρ) :=
      (sub_le_sub_left (hit a) 1).trans (Real.one_sub_le_exp_neg ρ)
    calc
      _ = (1 - Q.real {j | covers a j})^m := mass a
      _ ≤ (Real.exp (-ρ))^m := pow_le_pow_left₀ base upper _
      _ = Real.exp (-((m:ℝ)*ρ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-1 - Real.log (Fintype.card A)) := by apply Real.exp_le_exp.mpr; linarith
      _ = _ := by rw [Real.exp_sub, Real.exp_log card_pos]
  by_contra! noCover
  have allMissed : (⋃ a, missed a) = Set.univ := by
    ext book
    simpa only [Set.mem_iUnion, Set.mem_univ, iff_true, missed, Set.mem_ofPred_eq, not_exists]
      using noCover book
  have bound := measureReal_iUnion_fintype_le (μ := μ) missed
  rw [allMissed, probReal_univ] at bound
  have sumBound : ∑ a, μ.real (missed a) ≤ Real.exp (-1) := by
    calc
      _ ≤ ∑ _a : A, Real.exp (-1) / (Fintype.card A : ℝ) := sum_le_sum fun a _ => small a
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; field_simp
  exact (not_lt_of_ge (bound.trans sumBound)) (Real.exp_lt_one_iff.mpr (by norm_num))

/-- In a finite incidence table with constant row and column counts, a
uniform template hits each vertex with the column density. -/
theorem exists_finite_template_cover_of_regular_incidence {A J : Type*}
    [Fintype A] [Nonempty A] [Fintype J] [Nonempty J] (covers : A → J → Prop) {s : ℕ}
    (hs : 0 < s) (columns : ∀ j, Nat.card {a // covers a j} = s)
    (rows : ∀ a b, Nat.card {j // covers a j} = Nat.card {j // covers b j}) :
    ∃ book : Fin ⌈((Fintype.card A : ℝ)/s)*(1+Real.log (Fintype.card A))⌉₊ → J,
      ∀ a, ∃ i, covers a (book i) := by
  classical
  let : MeasurableSpace J := ⊤
  let : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  let jcard := Fintype.card J
  let acard := Fintype.card A
  have jpos : 0 < (jcard:ℝ) := by exact_mod_cast Fintype.card_pos
  have apos : 0 < (acard:ℝ) := by exact_mod_cast Fintype.card_pos
  have spos : 0 < (s:ℝ) := by exact_mod_cast hs
  let hitCount (a : A) := (univ.filter (covers a)).card
  have rowCount (a : A) : Nat.card {j // covers a j} = hitCount a := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have colCount (j : J) : (univ.filter (fun a => covers a j)).card = s := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using columns j
  have count (a : A) : acard * hitCount a = jcard*s := by
    calc
      _ = ∑ b : A, hitCount b := by
        have const (b : A) : hitCount b = hitCount a := by
          rw [← rowCount b, ← rowCount a]
          exact rows b a
        simp only [const, sum_const, card_univ, smul_eq_mul, acard]
      _ = ∑ j : J, (univ.filter (fun b : A => covers b j)).card := by
        simp only [hitCount, card_eq_sum_ones, sum_filter]
        exact sum_comm
      _ = _ := by simp [colCount, jcard]
  let p : J → ℝ := fun _ => 1 / (jcard:ℝ)
  have hp : IsProbVec p := by
    refine ⟨fun _ => by simp [p, jpos.le], ?_⟩
    simp only [p, sum_const, card_univ, nsmul_eq_mul]
    change (jcard:ℝ) * (1 / (jcard:ℝ)) = 1
    field_simp
  let Q := toMeasure p hp
  have inst : IsProbabilityMeasure Q := isProbabilityMeasure_toMeasure _
  have hit (a : A) : (s:ℝ)/acard ≤ Q.real {j | covers a j} := by
    change (s:ℝ)/acard ≤ (toMeasure p hp).real _
    rw [toMeasure_real hp _, eventMass_def, ← sum_filter, sum_const, nsmul_eq_mul]
    change (s:ℝ)/acard ≤ (hitCount a : ℝ)*(1/(jcard:ℝ))
    rw [mul_one_div]
    apply (div_le_div_iff₀ apos jpos).2
    have eq : (acard:ℝ) * (hitCount a:ℝ) = (jcard:ℝ)*s := by exact_mod_cast count a
    simpa only [mul_comm] using eq.ge
  have existsBook := exists_finite_template_cover Q covers (div_pos spos apos) hit
  have length : (1 + Real.log (Fintype.card A)) / ((s:ℝ)/acard) =
      (acard / (s:ℝ)) * (1 + Real.log (Fintype.card A)) := by rw [div_div_eq_mul_div]; ring
  rwa [length] at existsBook

end SublogLookahead.InformationTheory.SourceCoding
