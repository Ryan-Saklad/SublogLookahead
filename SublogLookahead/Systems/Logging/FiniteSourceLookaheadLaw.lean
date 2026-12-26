module

public import SublogLookahead.Systems.Logging.FiniteSideInformationStatement

@[expose] public section

/-! Source marginals and supported letters for the finite side-information tape. -/

namespace SublogLookahead.Systems.Logging

open Foundations.Probability
open Foundations.Sequence (tapeLaw tapeLaw_map_eval)
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

/-- The source projection of a memoryless source-channel tape has its iid source law. -/
theorem tapeLaw_compProd_measurePreserving_source {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (P : Measure X) [IsProbabilityMeasure P]
    (κ : Kernel X Y) [IsMarkovKernel κ] (n : ℕ) :
    MeasurePreserving (fun (w : Fin n → X × Y) i => (w i).1)
      (tapeLaw (P ⊗ₘ κ) n) (tapeLaw P n) := by
  refine ⟨Measurable.of_eval fun j => measurable_fst.comp (measurable_pi_apply j), ?_⟩
  have marginal : (P ⊗ₘ κ).map Prod.fst = P := Measure.fst_compProd P κ
  simpa only [tapeLaw, marginal] using
    (Measure.pi_map_pi (μ := fun _ : Fin n => P ⊗ₘ κ) (f := fun _ => Prod.fst)
      (fun _ => measurable_fst.aemeasurable))

/-- Almost every source-channel tape visits positive source atoms and positive
channel entries at every coordinate. -/
theorem tapeLaw_compProd_ae_positive {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure X) [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K) (n : ℕ) :
    ∀ᵐ w ∂tapeLaw (P ⊗ₘ hK.toKernel) n,
      ∀ j, 0 < P.real {(w j).1} ∧ 0 < K (w j).1 (w j).2 := by
  have atom : ∀ᵐ xy ∂(P ⊗ₘ hK.toKernel), 0 < P.real {xy.1} ∧ 0 < K xy.1 xy.2 := by
    apply Measure.ae_compProd_of_ae_ae (Set.toFinite _).measurableSet
    filter_upwards [ae_measureReal_singleton_pos P] with x hx
    filter_upwards [ae_measureReal_singleton_pos (hK.toKernel x)] with y hy
    exact ⟨hx, by simpa using hy⟩
  refine ae_all_iff.mpr fun j => ?_
  have hj : ∀ᵐ xy ∂(tapeLaw (P ⊗ₘ hK.toKernel) n).map (fun w => w j),
      0 < P.real {xy.1} ∧ 0 < K xy.1 xy.2 := by rwa [tapeLaw_map_eval]
  exact ae_of_ae_map (measurable_pi_apply j).aemeasurable hj

/-- Block success under the probability tape law is at most one. -/
theorem finiteSideInformationBlockSuccess_le_one {X Y M : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K)
    {n d : ℕ} (enc : (Fin n → X) → M) (dec : FiniteSideInformationDecoder n d M X Y) :
    finiteSideInformationBlockSuccess P hK enc dec ≤ 1 :=
  measureReal_le_one

end SublogLookahead.Systems.Logging
