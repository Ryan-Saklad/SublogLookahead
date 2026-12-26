module

public import SublogLookahead.Systems.Logging.BlockTypeCover
public import SublogLookahead.Systems.Logging.BlockColorNormalization
public import SublogLookahead.InformationTheory.GraphEntropy.EmpiricalPackingAverage
public import SublogLookahead.InformationTheory.GraphEntropy.SuccessPackingEntropy
public import SublogLookahead.InformationTheory.SourceCoding.ConditionalAEP

@[expose] public section

/-! Entropy and alphabet-size bounds for coverings of supported empirical types. -/

namespace SublogLookahead.Systems.Logging

open Finset MeasureTheory
open Foundations.Divergence Foundations.Probability
open Foundations.Sequence (tapeLaw)
open InformationTheory.GraphEntropy (empiricalPackingTypical supportedEmpiricalPackingTypical
  abs_sample_cost_sub_mean_le_of_empiricalPackingTypical rename entropy_le_log_card_of_exception)
open InformationTheory.SourceCoding (atom_iid mass_atoms_eq)

/-- All words in one exact type have equal iid source atom mass. -/
theorem tapeLaw_real_singleton_eq_of_same_type {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {n : ℕ} {reference w : Fin n → X}
    (hw : w ∈ blockTypeClass reference) :
    (tapeLaw P n).real {w} = (tapeLaw P n).real {reference} := by
  obtain ⟨σ,hσ⟩ := (equal_symbol_counts_iff_exists_coordPerm w reference).1 hw
  rw [← hσ, atom_iid, atom_iid]
  exact Fintype.prod_equiv σ _ _ (fun _ => rfl)

/-- The size of a supported typical exact type is bounded by its source entropy
plus the empirical tolerance times the sum of the absolute log atom masses. -/
theorem card_blockTypeClass_le_exp_entropy {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {τ : ℝ} {reference : Fin n → X} (typical : reference ∈ supportedEmpiricalPackingTypical P n τ) :
    (Nat.card (blockTypeClass reference) : ℝ) ≤
      Real.exp ((n:ℝ)*(entropy (fun a => P.real {a}) + τ*∑ a, |Real.log (P.real {a})|)) := by
  classical
  let A := entropy (fun a => P.real {a}) + τ*∑ a, |Real.log (P.real {a})|
  let info (a : X) := -Real.log (P.real {a})
  let T := blockTypeClass reference
  let μ := tapeLaw P n
  let q := μ.real {reference}
  have pos : 0 < q := by
    change 0 < (tapeLaw P n).real {reference}
    rw [atom_iid]
    exact prod_pos fun i _ => typical.2 i
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have dev := (abs_le.mp (abs_sample_cost_sub_mean_le_of_empiricalPackingTypical P info typical.1)).2
  have mean : (∑ a, P.real {a} * info a) = entropy (fun a => P.real {a}) := by
    rw [entropy_eq_neg_sum, ← sum_neg_distrib]
    simp [info]
  have upper : (∑ i, info (reference i)) ≤ (n:ℝ)*A := by
    rw [mul_comm]
    apply (div_le_iff₀ hnR).mp
    simp only [mean, info, abs_neg] at dev
    dsimp [A]
    linarith only [dev]
  have logAtom : Real.log q = ∑ i, Real.log (P.real {reference i}) := by
    change Real.log ((tapeLaw P n).real {reference}) = _
    rw [atom_iid, Real.log_prod (fun i _ => (typical.2 i).ne')]
  have lower : Real.exp (-((n:ℝ)*A)) ≤ q := by
    rw [← Real.exp_log pos, Real.exp_le_exp, logAtom]
    simpa only [info, sum_neg_distrib, neg_neg] using neg_le_neg upper
  have exact_mass : μ.real T = (Nat.card T : ℝ)*q := by
    rw [← mass_atoms_eq μ T, eventMass_def, ← sum_filter]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    calc
      _ = ∑ _w ∈ univ.filter (fun w => w ∈ T), q := by
        refine sum_congr rfl ?_
        intro w hw
        exact tapeLaw_real_singleton_eq_of_same_type P (mem_filter.1 hw).2
      _ = _ := by simp [nsmul_eq_mul]
  have cap : (Nat.card T : ℝ)*Real.exp (-((n:ℝ)*A)) ≤ 1 := by
    calc
      _ ≤ (Nat.card T : ℝ)*q := mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg _)
      _ = μ.real T := exact_mass.symm
      _ ≤ _ := measureReal_le_one
  calc
    (Nat.card T : ℝ) ≤ 1 / Real.exp (-((n:ℝ)*A)) :=
      (le_div_iff₀ (Real.exp_pos _)).2 cap
    _ = _ := by rw [one_div, ← Real.exp_neg, neg_neg]

/-- Give each exact type its own palette and use the prescribed coloring of
that type on every retained word in its fiber. -/
theorem exists_typeTagged_coloring {X Y : Type*} [Fintype X] [MeasurableSpace X]
    (P : Measure X) (K : X → Y → ℝ) {n M : ℕ} (good : Set (Fin n → X))
    (colors : ∀ w ∈ good, Nonempty (((finiteChannelBlockConfusability P K n).induce
      (blockTypeClass w)).Coloring (Fin M))) :
    Nonempty (((finiteChannelBlockConfusability P K n).induce good).Coloring
      ((X → Fin (n+1)) × Fin M)) := by
  classical
  let Word := Fin n → X
  let G := finiteChannelBlockConfusability P K n
  let Tag := X → Fin (n+1)
  let tag (w : Word) (a : X) : Fin (n+1) :=
    ⟨blockSymbolCount w a,Nat.lt_succ_of_le (blockSymbolCount_le w a)⟩
  let fiber (q : Tag) : Set Word := {w | tag w = q ∧ w ∈ good}
  have perTag (q : Tag) : Nonempty ((G.induce (fiber q)).Coloring (Fin M)) := by
    by_cases has : (fiber q).Nonempty
    · obtain ⟨reference,hr⟩ := has
      let c := (colors reference hr.2).some
      let send (w : fiber q) : blockTypeClass reference := ⟨w.val, fun a =>
        congrArg Fin.val (congrFun (w.2.1.trans hr.1.symm) a)⟩
      exact ⟨SimpleGraph.Coloring.mk (fun w => c (send w)) (fun edge => c.valid edge)⟩
    · have empty (w : fiber q) : False := has ⟨w.val,w.2⟩
      exact ⟨SimpleGraph.Coloring.mk (fun w => (empty w).elim) (fun {u _} _ => (empty u).elim)⟩
  let c (q : Tag) := (perTag q).some
  let paint (w : good) := (tag w.val,c (tag w.val) ⟨w.val,rfl,w.2⟩)
  refine ⟨SimpleGraph.Coloring.mk paint ?_⟩
  intro u v edge same
  have tags : tag u.val = tag v.val := congrArg Prod.fst same
  have changeTag (q : Tag) (hq : tag v.val = q) :
      c q ⟨v.val,hq,v.2⟩ = c (tag v.val) ⟨v.val,rfl,v.2⟩ := by subst q; rfl
  have eq : c (tag u.val) ⟨u.val,rfl,u.2⟩ = c (tag u.val) ⟨v.val,tags.symm,v.2⟩ :=
    (congrArg Prod.snd same).trans (changeTag _ tags.symm).symm
  have inducedEdge : (G.induce (fiber (tag u.val))).Adj ⟨u.val,rfl,u.2⟩
      ⟨v.val,tags.symm,v.2⟩ := edge
  exact (c (tag u.val)).valid inducedEdge eq

/-- A proper coloring on the retained words extends to the whole block
using singletons on the omitted words. The cost of the latter is charged
only on their source probability. Entropies in this bound are in nats. -/
theorem blockChromaticEntropy_le_of_retained_coloring {X Y C : Type*} [Fintype X]
    [Fintype C] [Nonempty C] [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Measure X) [IsProbabilityMeasure P] (K : X → Y → ℝ) {n : ℕ}
    (good : Set (Fin n → X))
    (c : ((finiteChannelBlockConfusability P K n).induce good).Coloring C) :
    blockChromaticEntropy P K n * Real.log 2 ≤ Real.log 2 + Real.log (Fintype.card C) +
      ((n:ℝ)*Real.log (Fintype.card X))*(tapeLaw P n).real goodᶜ := by
  classical
  let : Nonempty X := nonempty_of_isProbabilityMeasure P
  let Word := Fin n → X
  let G := finiteChannelBlockConfusability P K n
  let μ := tapeLaw P n
  let paint (w : Word) : C ⊕ Word := if h : w ∈ good then .inl (c ⟨w,h⟩) else .inr w
  let whole : G.Coloring (C ⊕ Word) := SimpleGraph.Coloring.mk paint <| by
    intro u v edge same
    change (if h : u ∈ good then Sum.inl (c ⟨u,h⟩) else Sum.inr u) =
      (if h : v ∈ good then Sum.inl (c ⟨v,h⟩) else Sum.inr v) at same
    by_cases hu : u ∈ good
    · by_cases hv : v ∈ good
      · simp only [dite_eq_left hu, dite_eq_left hv] at same
        have inducedEdge : (G.induce good).Adj ⟨u,hu⟩ ⟨v,hv⟩ := edge
        exact c.valid inducedEdge (Sum.inl.inj same)
      · simp [hu,hv] at same
    · by_cases hv : v ∈ good
      · simp [hu,hv] at same
      · exact edge.ne (by simpa [hu,hv] using same)
  let renamed := rename G whole
  let f : Word → Word := renamed
  let s : Finset Word := univ.image (fun j : C => Function.invFun whole (.inl j))
  have inside : good ⊆ f ⁻¹' (s : Set Word) := by
    intro w hw
    change Function.invFun whole (paint w) ∈ s
    refine mem_image.2 ⟨c ⟨w,hw⟩,mem_univ _,?_⟩
    simp [paint,hw]
  have hf : Measurable f := measurable_of_finite f
  let ν := μ.map f
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have prob := isProbVec_measureReal ν
  have card : s.card ≤ Fintype.card C := card_image_le.trans_eq card_univ
  have limit := entropy_le_log_card_of_exception prob s (A := Fintype.card C) Fintype.card_pos card
  have missed : ν.real (s : Set Word)ᶜ ≤ μ.real goodᶜ := by
    change (μ.map f).real (s : Set Word)ᶜ ≤ μ.real goodᶜ
    rw [map_measureReal_apply hf ((Set.toFinite _).measurableSet)]
    exact measureReal_mono (fun w hw hg => hw (inside hg))
  rw [mass_atoms_eq] at limit
  have Xpos : 1 ≤ (Fintype.card X : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have logSize : Real.log (Fintype.card Word) = (n:ℝ)*Real.log (Fintype.card X) := by
    simp only [Word, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have colored := mul_le_mul_of_nonneg_right (blockChromaticEntropy_le_map_bits P K renamed)
    (Real.log_pos one_lt_two).le
  rw [← entropy_eq_entropyBits_mul_log_two] at colored
  rw [logSize] at limit
  have weighted := mul_le_mul_of_nonneg_left missed
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Real.log_nonneg Xpos))
  linarith only [colored,limit,weighted]

end SublogLookahead.Systems.Logging
