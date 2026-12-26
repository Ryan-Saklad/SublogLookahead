module

import SublogLookahead.Foundations.Probability.AtomMass
public import SublogLookahead.Foundations.Probability.Coupling
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-! # Fixed-length central codes with side information

At each blocklength the source alphabet can contain a whole noise block. The
converse allows the encoder to read that entire source. The side-information
fiber contains at most one correctly decoded answer per message. -/

namespace SublogLookahead.InformationTheory.SourceCoding
open SublogLookahead.Foundations.Probability (eventMass eventMass_def)

open scoped BigOperators
open Filter Topology

noncomputable section
variable {Ω X Z M : Type*} [Fintype Ω] [Fintype X] [Fintype M]

open MeasureTheory in
theorem mass_atoms_eq {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure A) [IsFiniteMeasure μ] (s : Set A) :
    eventMass (fun a => μ.real {a}) s = μ.real s :=
  SublogLookahead.Foundations.Probability.eventMass_measureReal_singleton μ s

/-- A counting converse valid even when the centralized encoder reads the source
noise beyond the observable pair (x,z). Here `cap x` bounds the *joint* mass
of every typical (x,z) atom, e.g. P(x) times a conditional probability cutoff. -/
theorem correct_mass_le (w : Ω → ℝ) (hw : ∀ u, 0 ≤ w u)
    (side : Ω → X) (answer : Ω → Z) (enc : Ω → M) (dec : X → M → Z)
    (typical : X → Finset Z) (cap : X → ℝ) (hc : ∀ x, 0 ≤ cap x)
    (hatom : ∀ x z, z ∈ typical x → eventMass w {u | side u = x ∧ answer u = z} ≤ cap x) :
    eventMass w {u | dec (side u) (enc u) = answer u} ≤
      eventMass w {u | answer u ∉ typical (side u)} + (Fintype.card M : ℝ) * ∑ x, cap x := by
  classical
  let good (x : X) (m : M) (u : Ω) :=
    side u = x ∧ enc u = m ∧ dec x m = answer u ∧ answer u ∈ typical x
  have hpart : ∀ u, (if dec (side u) (enc u) = answer u then w u else 0) ≤
      (if answer u ∉ typical (side u) then w u else 0) +
        ∑ x, ∑ m, if good x m u then w u else 0 := by
    intro u
    by_cases h : dec (side u) (enc u) = answer u
    · by_cases ht : answer u ∈ typical (side u)
      · simp only [h, ht, not_true_eq_false, ite_false, ite_true, zero_add]
        calc w u = (if good (side u) (enc u) u then w u else 0) := by simp [good,h,ht]
             _ ≤ ∑ m, if good (side u) m u then w u else 0 :=
               Finset.single_le_sum (f := fun m => if good (side u) m u then w u else 0)
                 (fun m _ => by split <;> simp [hw]) (Finset.mem_univ _)
             _ ≤ ∑ x, ∑ m, if good x m u then w u else 0 :=
               Finset.single_le_sum (f := fun x => ∑ m, if good x m u then w u else 0)
                 (fun x _ => Finset.sum_nonneg fun m _ => by split <;> simp [hw]) (Finset.mem_univ _)
      · simp only [h, ht, not_false_eq_true, ite_true, le_add_iff_nonneg_right]
        exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun m _ => by split <;> simp [hw]
    · simp only [h, ite_false]
      exact add_nonneg (by split <;> simp [hw]) (Finset.sum_nonneg fun x _ =>
        Finset.sum_nonneg fun m _ => by split <;> simp [hw])
  have hcell (x : X) (m : M) : (∑ u, if good x m u then w u else 0) ≤ cap x := by
    by_cases ht : dec x m ∈ typical x
    · apply le_trans _ (hatom x (dec x m) ht)
      unfold eventMass
      apply Finset.sum_le_sum
      intro u _
      by_cases hg : good x m u
      · simp [hg, hg.1, hg.2.2.1.symm]
      · simp only [hg, ite_false]
        split <;> simp [hw]
    · have hempty (u : Ω) : ¬ good x m u := fun h => ht (h.2.2.1.symm ▸ h.2.2.2)
      simpa [hempty] using hc x
  unfold eventMass
  simp only [Set.mem_ofPred_eq]
  calc _ ≤ ∑ u, ((if answer u ∉ typical (side u) then w u else 0) +
                   ∑ x, ∑ m, if good x m u then w u else 0) := Finset.sum_le_sum fun u _ => hpart u
       _ ≤ _ := by
         rw [Finset.sum_add_distrib]
         apply add_le_add
         · apply Finset.sum_le_sum
           intro u _
           by_cases ht : answer u ∈ typical (side u) <;> simp [ht]
         rw [Finset.mul_sum]
         rw [Finset.sum_comm]
         apply Finset.sum_le_sum
         intro x _
         rw [Finset.sum_comm]
         calc _ ≤ ∑ _m : M, cap x := Finset.sum_le_sum fun m _ => hcell x m
              _ = _ := by simp
end
end SublogLookahead.InformationTheory.SourceCoding
