module

public import SublogLookahead.Systems.Logging.FiniteSourceLookaheadLaw

@[expose] public section

/-! Relabeling a finite source on its positive atom support preserves achievable rates. -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Filter Foundations.Probability
open Foundations.Sequence (tapeLaw)
open scoped ProbabilityTheory Topology

/-- The positive atoms of a finite source law. -/
abbrev FiniteSourceSupport {X : Type*} [MeasurableSpace X] (P : Measure X) :=
  {x : X // 0 < P.real {x}}

noncomputable instance {X : Type*} [Finite X] [MeasurableSpace X] (P : Measure X) :
    Fintype (FiniteSourceSupport P) := Fintype.ofFinite _

/-- The same finite source expressed on its positive atoms. -/
noncomputable def finiteSourceSupportedLaw {X : Type*} [MeasurableSpace X] (P : Measure X) :
    Measure (FiniteSourceSupport P) :=
  P.comap Subtype.val

variable {X Y : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

instance (P : Measure X) [IsProbabilityMeasure P] : IsProbabilityMeasure (finiteSourceSupportedLaw P) := by
  have hs : MeasurableSet {x : X | 0 < P.real {x}} := (Set.toFinite _).measurableSet
  apply (MeasurableEmbedding.subtype_coe hs).isProbabilityMeasure_comap
  filter_upwards [ae_measureReal_singleton_pos P] with x hx
  exact ⟨⟨x,hx⟩,rfl⟩

theorem finiteSourceSupportedLaw_map (P : Measure X) [IsProbabilityMeasure P] :
    (finiteSourceSupportedLaw P).map Subtype.val = P := by
  have hs : MeasurableSet {x : X | 0 < P.real {x}} := (Set.toFinite _).measurableSet
  exact (map_comap_subtype_coe hs P).trans
    (Measure.restrict_eq_self_of_ae_mem (ae_measureReal_singleton_pos P))

theorem finiteSourceSupportedLaw_fullSupport (P : Measure X) [IsProbabilityMeasure P] :
    IsFullSupportMeasure (finiteSourceSupportedLaw P) := by
  apply isFullSupportMeasure_iff_real_pos.mpr
  intro x
  have preimage : (Subtype.val : FiniteSourceSupport P → X) ⁻¹' {x.val} = {x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
  have eq : (finiteSourceSupportedLaw P) {x} = P {x.val} := by
    calc
      _ = ((finiteSourceSupportedLaw P).map Subtype.val) {x.val} := by
        rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton _), preimage]
      _ = _ := by rw [finiteSourceSupportedLaw_map]
  change 0 < ENNReal.toReal ((finiteSourceSupportedLaw P) {x})
  rw [eq]
  exact x.property

section Relabel

variable {U : Type*} [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

private theorem joint_atom {A : Type*} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (P : Measure A) [IsProbabilityMeasure P]
    {K : A → Y → ℝ} (hK : IsRowStochastic K) (x : A) (y : Y) :
    (P ⊗ₘ hK.toKernel) {(x,y)} = P {x} * ENNReal.ofReal (K x y) := by
  rw [← Set.singleton_prod_singleton, Measure.compProd_apply_prod
    (measurableSet_singleton _) (measurableSet_singleton _), lintegral_singleton,
    IsRowStochastic.toKernel_apply, toMeasure_apply_singleton, mul_comm]

private theorem joint_relabel
    (P : Measure U) [IsProbabilityMeasure P] (Q : Measure X) [IsProbabilityMeasure Q]
    (f : U ↪ X) (mapped : P.map f = Q) {K : X → Y → ℝ} (hK : IsRowStochastic K)
    (hF : IsRowStochastic (fun u y => K (f u) y)) :
    (P ⊗ₘ hF.toKernel).map (fun xy : U × Y => (f xy.1, xy.2)) = Q ⊗ₘ hK.toKernel := by
  apply Measure.ext_of_singleton
  rintro ⟨x,y⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _), joint_atom Q hK,
    ← mapped, Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  by_cases hx : ∃ u, f u = x
  · obtain ⟨u,rfl⟩ := hx
    have first : (f : U → X) ⁻¹' {f u} = {u} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact f.injective.eq_iff
    have both : (fun xy : U × Y => (f xy.1, xy.2)) ⁻¹' {(f u,y)} = {(u,y)} := by
      ext w
      obtain ⟨v,z⟩ := w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, f.injective.eq_iff]
    rw [first, both, joint_atom P hF]
  · have first : (f : U → X) ⁻¹' {x} = ∅ := by
      ext v
      exact ⟨fun hv => (hx ⟨v,hv⟩).elim, False.elim⟩
    have both : (fun xy : U × Y => (f xy.1, xy.2)) ⁻¹' {(x,y)} = ∅ := by
      ext w
      obtain ⟨v,z⟩ := w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_empty_iff_false]
      exact ⟨fun h => hx ⟨v, h.1⟩, False.elim⟩
    rw [first, both, measure_empty, measure_empty, zero_mul]

variable (P : Measure U) [IsProbabilityMeasure P] (Q : Measure X) [IsProbabilityMeasure Q]
  (f : U ↪ X) (mapped : P.map f = Q) (g : X → U) (roundTrip : Function.LeftInverse g f)
  {K : X → Y → ℝ} (hK : IsRowStochastic K) (hF : IsRowStochastic (fun u y => K (f u) y))

include mapped in
private theorem relabel_tape (n : ℕ) :
    MeasurePreserving (fun (w : Fin n → U × Y) j => (f (w j).1, (w j).2))
      (tapeLaw (P ⊗ₘ hF.toKernel) n) (tapeLaw (Q ⊗ₘ hK.toKernel) n) := by
  refine ⟨measurable_of_finite _, ?_⟩
  simpa only [tapeLaw, joint_relabel P Q f mapped hK hF] using
    (Measure.pi_map_pi (μ := fun _ : Fin n => P ⊗ₘ hF.toKernel)
      (f := fun _ xy => (f xy.1, xy.2)) (fun _ => (measurable_of_finite _).aemeasurable))

include mapped roundTrip in
/-- An injective relabeling preserves whole-block success when the encoder
and decoder use the same message on either alphabet. -/
theorem finiteSideInformationBlockSuccess_relabel_of_leftInverse {n d : ℕ} {M : Type*}
    (enc : (Fin n → U) → M) (dec : FiniteSideInformationDecoder n d M U Y) :
    finiteSideInformationBlockSuccess Q hK (fun s => enc (fun j => g (s j)))
      (fun m i y => f (dec m i y)) = finiteSideInformationBlockSuccess P hF enc dec := by
  let e := relabel_tape P Q f mapped hK hF n
  unfold finiteSideInformationBlockSuccess
  rw [← e.map_eq, map_measureReal_apply e.measurable (Set.toFinite _).measurableSet]
  congr 1
  ext w
  change (∀ i, f (dec (enc (fun j => g (f (w j).1))) i (fun j _ => (w j).2)) = f (w i).1)
    ↔ _
  simp only [roundTrip _, f.injective.eq_iff, Set.mem_ofPred_eq]

include mapped roundTrip in
/-- Restricting a decoder to an injectively relabeled alphabet preserves every
successful reconstruction even if the original decoder sometimes leaves the image. -/
theorem finiteSideInformationBlockSuccess_relabel_le {n d : ℕ} {M : Type*}
    (enc : (Fin n → X) → M) (dec : FiniteSideInformationDecoder n d M X Y) :
    finiteSideInformationBlockSuccess Q hK enc dec ≤ finiteSideInformationBlockSuccess P hF
      (fun s => enc (fun j => f (s j))) (fun m i y => g (dec m i y)) := by
  let e := relabel_tape P Q f mapped hK hF n
  unfold finiteSideInformationBlockSuccess
  rw [← e.map_eq, map_measureReal_apply e.measurable (Set.toFinite _).measurableSet]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w good i
  change g (dec (enc (fun j => f (w j).1)) i (fun j _ => (w j).2)) = (w i).1
  have h : dec (enc (fun j => f (w j).1)) i (fun j _ => (w j).2) = f (w i).1 := good i
  rw [h, roundTrip _]

end Relabel

end SublogLookahead.Systems.Logging
