module

public import SublogLookahead.Systems.Logging.FiniteSideInformationStatement
public import SublogLookahead.InformationTheory.GraphEntropy.NonconfusableColor
public import SublogLookahead.InformationTheory.SourceCoding.SideInfoAchievability

@[expose] public section

/-! # Zero-lookahead savings from nonconfusable symbols -/

namespace SublogLookahead.Systems.Logging

open Foundations.Divergence Foundations.Probability
open Foundations.Sequence (tapeLaw tapeLaw_map_eval)
open InformationTheory.GraphEntropy InformationTheory.SourceCoding
open MeasureTheory Filter
open scoped ProbabilityTheory Topology

/-- An iid color code with no side information in its own decoder gives strict
rate savings for any pair of positive-mass inputs with disjoint output supports. -/
theorem finiteSideInformationNonconfusableAchievability :
    FiniteSideInformationNonconfusableAchievability := by
  classical
  intro X Y _ _ _ _ _ _ P _ K hK a b hab ha hb hdisjoint
  let p (x : X) := P.real {x}
  obtain ⟨color, read, _, hgap, hread⟩ :=
    nonconfusableColor (isProbVec_measureReal P) K hab ha hb hdisjoint
  let Q := P.map color
  have hcolor : Measurable color := measurable_of_countable _
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hcolor.aemeasurable).mpr inferInstance
  have hmass (c : X) : Q.real {c} = pushMass color p c := by
    rw [map_measureReal_apply hcolor (measurableSet_singleton _), ← mass_atoms_eq]
    rfl
  have hbits : bits Q = entropyBits (pushMass color p) := by
    change entropyBits (fun c => Q.real {c}) = _
    simp only [hmass]
  let r := (bits Q + entropyBits p) / 2
  have hrate : bits Q < r := by
    dsimp [r]
    rw [hbits]
    linarith
  have hlow : r < entropyBits p := by
    dsimp [r]
    rw [hbits]
    linarith
  let constPair (c : X) : Unit × X := ((), c)
  let ν := Q.map constPair
  have hconst : Measurable constPair := measurable_of_countable _
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hconst.aemeasurable).mpr inferInstance
  obtain ⟨f, g, hg⟩ := side_info_achievability ν
    (show Hbits ν < r by rw [Hbits_const_eq_bits]; exact hrate)
  let enc (n : ℕ) (x : Fin n → X) := f n (color ∘ x)
  let dec (n : ℕ) : FiniteSideInformationDecoder n 0 (Bins n r) X Y :=
    fun msg i y => read (g n (fun _ => ()) msg i) (y i (by simp))
  have hnonneg : 0 ≤ r := calc
    0 ≤ Hbits ν := Hbits_nonneg ν
    _ = bits Q := Hbits_const_eq_bits Q
    _ ≤ r := hrate.le
  refine ⟨r, hnonneg, hlow, enc, dec, ?_⟩
  let μ := P ⊗ₘ hK.toKernel
  let pair (xy : X × Y) : Unit × X := constPair (color xy.1)
  have hpair : Measurable pair := measurable_of_countable _
  have hν : μ.map pair = ν := by
    change μ.map (constPair ∘ color ∘ Prod.fst) = (P.map color).map constPair
    rw [← Measure.map_map hconst (hcolor.comp measurable_fst), ← Measure.map_map hcolor measurable_fst]
    change ((P ⊗ₘ hK.toKernel).fst.map color).map constPair = _
    rw [Measure.fst_compProd]
  have hpos : ∀ᵐ xy ∂μ, 0 < K xy.1 xy.2 := by
    apply Measure.ae_compProd_of_ae_ae (Set.toFinite _).measurableSet
    exact ae_of_all _ fun x => by simpa using ae_measureReal_singleton_pos (hK.toKernel x)
  let good (n : ℕ) : Set (Fin n → X × Y) :=
    {w | ∀ i, dec n (enc n (fun j => (w j).1)) i (fun j _ => (w j).2) = (w i).1}
  let colorError (n : ℕ) : Set (Fin n → Unit × X) :=
    {u | g n (fun i => (u i).1) (f n (fun i => (u i).2)) ≠ (fun i => (u i).2)}
  have hbound (n : ℕ) : 1 - (tapeLaw μ n).real (good n) ≤ (tapeLaw ν n).real (colorError n) := by
    let lift (w : Fin n → X × Y) (i : Fin n) := pair (w i)
    have hlift : Measurable lift := measurable_pi_iff.mpr fun i => hpair.comp (measurable_pi_apply i)
    have hlaw : (tapeLaw μ n).map lift = tapeLaw ν n := by
      rw [← hν]
      exact Measure.pi_map_pi fun _ => hpair.aemeasurable
    have hposTape : ∀ᵐ w ∂tapeLaw μ n, ∀ i, 0 < K (w i).1 (w i).2 := by
      refine ae_all_iff.mpr fun i => ?_
      have hi : ∀ᵐ xy ∂(tapeLaw μ n).map (fun w => w i), 0 < K xy.1 xy.2 := by
        rwa [tapeLaw_map_eval]
      exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hi
    rw [← hlaw, map_measureReal_apply hlift (Set.toFinite _).measurableSet,
      ← probReal_univ (μ := tapeLaw μ n), ← measureReal_compl (Set.toFinite _).measurableSet]
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hposTape] with w hw hbad
    show lift w ∈ colorError n
    refine color_block_error_subset hread (f n) (g n (fun _ => ()))
      (a := ((fun i => (w i).1), fun i => (w i).2)) ⟨hw, ?_⟩
    intro hword
    exact hbad (fun i => congrFun hword i)
  have herr : Tendsto (fun n => 1 - (tapeLaw μ n).real (good n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => sub_nonneg.mpr measureReal_le_one) hbound hg
  have hsuccess := tendsto_const_nhds (x := (1 : ℝ)) |>.sub herr
  simpa [finiteSideInformationBlockSuccess, good, μ] using hsuccess

end SublogLookahead.Systems.Logging
