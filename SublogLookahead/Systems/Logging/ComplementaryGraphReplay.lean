module

public import SublogLookahead.Systems.Logging.ComplementaryGraphReplayStatement
public import SublogLookahead.Systems.Logging.LookaheadPackingStrongConverse
public import SublogLookahead.Systems.Logging.LookaheadPackingConverse
public import SublogLookahead.Systems.Logging.GraphPackingBudget
public import SublogLookahead.InformationTheory.GraphEntropy.TypicalPackingCapacity

@[expose] public section

namespace SublogLookahead.Systems.Logging

open MeasureTheory Filter Foundations.Divergence
open InformationTheory.GraphEntropy

theorem finite_side_information_packing_converse : FiniteSideInformationPackingConverse :=
  finite_side_information_packing_converse_of_budget graph_packing_word_budget

theorem finite_side_information_packing_strong_converse : FiniteSideInformationPackingStrongConverse :=
  finite_side_information_packing_strong_converse_of_finite finite_side_information_packing_converse

theorem finite_side_information_complementary_strong_converse :
    FiniteSideInformationComplementaryStrongConverse := by
  intro X Y _ _ _ _ _ _ P _ K hK d hd M _ enc dec r hr hM
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure P
  let G := finiteChannelBlockConfusability P K
  change r < entropy (fun x => P.real {x}) - typicalPackingCapacity P G at hr
  obtain ⟨C, τ, _, hCr, hτ, size⟩ :=
    exists_typicalPackingSize_bound_of_capacity_lt P G (r := entropy (fun x => P.real {x}) - r)
      (by linarith only [hr])
  have edges (e : ℕ) {z z' : Fin e → X} (h : (G e).Adj z z') :
      ∀ i, ∃ y, 0 < K (z i) y ∧ 0 < K (z' i) y := h.2.2.2
  have hpacking : ∀ᶠ e : ℕ in atTop, 1 ≤ typicalPackingSize P (G e) τ ∧
      Real.log (typicalPackingSize P (G e) τ) ≤ (e : ℝ) * C ∧
      ∀ S : Finset (Fin e → X), (S : Set _) ⊆ supportedEmpiricalPackingTypical P e τ →
        (G e).IsIndepSet (S : Set _) → S.card ≤ typicalPackingSize P (G e) τ := by
    filter_upwards [size] with e he
    exact ⟨le_max_left .., he, fun _ hS hi => card_le_typicalPackingSize hS hi⟩
  have rate : r + C < entropy (fun x => P.real {x}) := by linarith only [hCr]
  exact finite_side_information_packing_strong_converse P hK G
    edges hτ _ hpacking d hd M enc dec r rate hM

end SublogLookahead.Systems.Logging
