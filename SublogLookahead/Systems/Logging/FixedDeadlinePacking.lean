module

public import SublogLookahead.Systems.Logging.FixedDeadlineWordError
public import SublogLookahead.InformationTheory.GraphEntropy.PrefixBranchPacking

@[expose] public section

/-! Product weight bounds for reliably decoded words at fixed deadlines. -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Finset Foundations.Probability
open InformationTheory.GraphEntropy (prefix_branch_weight_le_one)
open Foundations.Sequence (tapeLaw)

variable {X Y M : Type*} [Fintype X] [Fintype Y] [Fintype M]
  [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  {K : X → Y → ℝ} {n d L : ℕ}

/-- Group source words by message and short tail. The words whose conditional
errors are less than half the chunk overlap floor form a tree with independent
branches. The product weights are consequently bounded by the number of
message and tail pairs. -/
theorem fixedDeadline_reliable_words_weight_le (hK : IsRowStochastic K)
    {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (floor : ∀ x x', (∃ y, 0 < K x y ∧ 0 < K x' y) → β ≤ massOverlap (K x) (K x'))
    (enc : (Fin n → X) → M) (dec : FiniteSideInformationDecoder n d M X Y)
    (weight : (Fin L → X) → ℝ) (nonneg : ∀ a, 0 ≤ weight a)
    (pack : ∀ T : Finset (Fin L → X), (deadlineGraph L d K).IsIndepSet (T : Set _) →
      ∑ a ∈ T, weight a ≤ 1) :
    (∑ s ∈ univ.filter (fun s => finiteDeadlineWordError hK dec (enc s) s < β^L/2),
      ∏ b : Fin (n / L), weight (replayChunk s b)) ≤
      (Fintype.card M : ℝ) * (Fintype.card X : ℝ)^(n%L) := by
  classical
  let S := univ.filter (fun s => finiteDeadlineWordError hK dec (enc s) s < β^L/2)
  let rest (s : Fin n → X) (i : Fin (n%L)) := s (replayChunkIndex n L (.inr i))
  let key (s : Fin n → X) := (enc s, rest s)
  let chunks (s : Fin n → X) (b : Fin (n / L)) := replayChunk s b
  change ∑ s ∈ S, ∏ b, weight (chunks s b) ≤ _
  let fiber (z : M × (Fin (n%L) → X)) := S.filter (fun s => key s = z)
  have cell (z : M × (Fin (n%L) → X)) :
      ∑ s ∈ fiber z, ∏ b, weight (chunks s b) ≤ 1 := by
    have inj : Set.InjOn chunks (fiber z : Set (Fin n → X)) := by
      intro s hs t ht eq
      have he := (Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm
      funext i
      obtain ⟨j, rfl⟩ := (replayChunkIndex n L).surjective i
      cases j with
      | inl p => exact congrFun (congrFun eq p.1) p.2
      | inr j => exact congrFun (congrArg Prod.snd he) j
    let value (s : Fin (n/L) → Fin L → X) := ∏ b, weight (s b)
    change (∑ s ∈ fiber z, value (chunks s)) ≤ 1
    rw [← Finset.sum_image inj]
    apply prefix_branch_weight_le_one _ _ nonneg pack
    intro s hs t ht b past edge
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp ht
    have hs₀ := Finset.mem_filter.mp hs'
    have ht₀ := Finset.mem_filter.mp ht'
    have he := congrArg Prod.fst (hs₀.2.trans ht₀.2.symm)
    change enc s' = enc t' at he
    have e := deadlineWordError_add_ge_of_chunk_conflict hK hβ hβ₁ floor dec (enc s') b past edge
    rw [he] at e
    have a := (Finset.mem_filter.mp hs₀.1).2
    have b := (Finset.mem_filter.mp ht₀.1).2
    rw [he] at a
    linarith
  calc
    _ = ∑ z : M × (Fin (n%L) → X), ∑ s ∈ fiber z, ∏ b, weight (chunks s b) :=
      (Finset.sum_fiberwise_of_maps_to (fun s _ => Finset.mem_univ (key s)) _).symm
    _ ≤ ∑ _z : M × (Fin (n%L) → X), (1 : ℝ) := Finset.sum_le_sum fun z _ => cell z
    _ = _ := by simp

/-- If each reliable word has source mass at most a constant times its product
packing weight, then nearly perfect block success forces nearly all source mass
to fit within the weighted message budget. -/
theorem fixedDeadline_success_le_of_word_mass (P : Measure X) [IsProbabilityMeasure P]
    (hK : IsRowStochastic K) {β : ℝ} (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (floor : ∀ x x', (∃ y, 0 < K x y ∧ 0 < K x' y) → β ≤ massOverlap (K x) (K x'))
    (enc : (Fin n → X) → M) (dec : FiniteSideInformationDecoder n d M X Y)
    (weight : (Fin L → X) → ℝ) (nonneg : ∀ a, 0 ≤ weight a)
    (pack : ∀ T : Finset (Fin L → X), (deadlineGraph L d K).IsIndepSet (T : Set _) →
      ∑ a ∈ T, weight a ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) {A : Set (Fin n → X)}
    (mass : ∀ s ∈ A, (tapeLaw P n).real {s} ≤
      c * ∏ b : Fin (n / L), weight (replayChunk s b)) :
    1 - (tapeLaw P n).real Aᶜ -
      c * ((Fintype.card M : ℝ) * (Fintype.card X : ℝ)^(n%L)) ≤
        (1 - finiteSideInformationBlockSuccess P hK enc dec) / (β^L/2) := by
  classical
  let Good := {s : Fin n → X | finiteDeadlineWordError hK dec (enc s) s < β^L/2}
  have packGood : (tapeLaw P n).real (Good ∩ A) ≤
      c * ((Fintype.card M : ℝ) * (Fintype.card X : ℝ)^(n%L)) := by
    have eq : Good ∩ A = (↑(univ.filter (fun s => s ∈ Good ∩ A)) : Set (Fin n → X)) := by
      ext s
      simp
    rw [eq, ← sum_measureReal_singleton]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (fixedDeadline_reliable_words_weight_le hK hβ.le hβ₁ floor enc dec weight nonneg pack) hc)
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum (fun s hs => mass s (Finset.mem_filter.mp hs).2.2)).trans
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.1⟩)
      (fun s _ _ => mul_nonneg hc (Finset.prod_nonneg fun _ _ => nonneg _))
  have markov : (tapeLaw P n).real Goodᶜ ≤
      (1 - finiteSideInformationBlockSuccess P hK enc dec) / (β^L/2) := by
    have hpos : 0 < β^L/2 := by positivity
    apply (le_div_iff₀ hpos).2
    rw [finiteDeadlineWordError_mean]
    have eq : Goodᶜ = (↑(univ.filter (fun s => s ∈ Goodᶜ)) : Set (Fin n → X)) := by ext s; simp
    conv_lhs => rw [eq, ← sum_measureReal_singleton, Finset.sum_mul]
    apply (Finset.sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left
      (le_of_not_gt (Finset.mem_filter.mp hs).2) measureReal_nonneg)).trans
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun s _ _ => mul_nonneg measureReal_nonneg (finiteDeadlineWordError_nonneg hK dec (enc s) s))
  have decomp : (tapeLaw P n).real Good ≤ (tapeLaw P n).real (Good ∩ A) +
      (tapeLaw P n).real Aᶜ := by
    apply le_trans (measureReal_mono (fun s hs => ?_) (measure_ne_top _ _))
      (measureReal_union_le _ _)
    by_cases h : s ∈ A
    · exact Or.inl ⟨hs,h⟩
    · exact Or.inr h
  rw [measureReal_compl (Set.toFinite Good).measurableSet, probReal_univ] at markov
  linarith

end SublogLookahead.Systems.Logging
