module

public import SublogLookahead.Systems.Logging.BlockTypeAsymptotics
public import SublogLookahead.Systems.Logging.DivergingLookaheadRate

@[expose] public section

/-! The reverse Marton inequality and the resulting exact growing-lookahead rate. -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Finset Filter
open Foundations.Divergence Foundations.Probability
open Foundations.Sequence (tapeLaw tapeLaw_map_eval)
open InformationTheory.GraphEntropy (typicalPackingCapacity)
open scoped Topology

private theorem normalizedBlockChromaticEntropy_mul_log_le_source {X Y : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (K : X → Y → ℝ) : normalizedBlockChromaticEntropy P K * Real.log 2 ≤
      entropy (fun a => P.real {a}) := by
  let c : (finiteChannelBlockConfusability P K 1).Coloring X :=
    SimpleGraph.Coloring.mk (fun w => w 0) (fun {u v} edge eq => edge.1 (funext fun i => by
      have h : i = 0 := Subsingleton.elim _ _
      simpa only [h] using eq))
  have h := blockChromaticEntropy_le_map_bits P K c
  change blockChromaticEntropy P K 1 ≤ entropyBits (fun a =>
    ((tapeLaw P 1).map fun w => w 0).real {a}) at h
  rw [tapeLaw_map_eval P (0 : Fin 1)] at h
  have norm := normalizedBlockChromaticEntropy_le_at P K (k := 1) one_pos
  simp only [Nat.cast_one,div_one] at norm
  rw [entropy_eq_entropyBits_mul_log_two]
  exact mul_le_mul_of_nonneg_right (norm.trans h) (Real.log_pos one_lt_two).le

/-- Marton's capacity identity in the reverse direction, for the supported
typical packing capacity and the normalized strong-block chromatic entropy. -/
theorem normalizedBlockChromaticEntropy_le_capacity_form {X Y : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (K : X → Y → ℝ) : normalizedBlockChromaticEntropy P K ≤
      finiteChannelComplementaryGraphEntropy P K / Real.log 2 := by
  classical
  let C := typicalPackingCapacity P (finiteChannelBlockConfusability P K)
  let H := entropy (fun a => P.real {a})
  let norm := normalizedBlockChromaticEntropy P K * Real.log 2
  let L := ∑ a, |Real.log (P.real {a})|
  have logPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  apply (le_div_iff₀ logPos).2
  change norm ≤ H-C
  by_cases hC : 0 < C
  · by_contra! gap
    let δ := norm - (H-C)
    have hδ : 0 < δ := sub_pos.mpr gap
    let ε := min (C/4) (δ/8)
    let η := min (1/2) (δ/(8*(C+1)))
    have εpos : 0 < ε := lt_min (by positivity) (by positivity)
    have εsmall : ε ≤ C/4 := min_le_left _ _
    have εgap : ε ≤ δ/8 := min_le_right _ _
    have ηpos : 0 < η := lt_min (by norm_num) (by positivity)
    have ηsmall : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have ηcost : η*C ≤ δ/8 := by
      have h := (le_div_iff₀ (show 0 < 8*(C+1) by positivity)).1
        (show η ≤ δ/(8*(C+1)) from min_le_right _ _)
      nlinarith [ηpos.le]
    let Support := {a : X // 0 < P.real {a}}
    let : Nonempty Support := finite_source_support_nonempty P
    obtain ⟨first,minMass⟩ := Finite.exists_min (fun a : Support => P.real {a.val})
    let γ := P.real {first.val}
    have γpos : 0 < γ := first.2
    have Lpos : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
    let τ := min (η*γ/2) (δ/(8*(L+1)))
    have τpos : 0 < τ := lt_min (by positivity) (by positivity)
    have τcost : τ*L ≤ δ/8 := by
      have h := (le_div_iff₀ (show 0 < 8*(L+1) by positivity)).1
        (show τ ≤ δ/(8*(L+1)) from min_le_right _ _)
      nlinarith [τpos.le]
    have slack : 2*τ ≤ η*γ := by linarith [show τ ≤ η*γ/2 from min_le_left _ _]
    have logsmall : ∀ᶠ k : ℕ in atTop,
        (Fintype.card X : ℝ)*(Real.log ((k:ℝ)+1)/(k:ℝ)) < ε := by
      have h : Tendsto (fun k : ℕ => (Fintype.card X : ℝ)*(Real.log ((k:ℝ)+1)/(k:ℝ)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_log_succ_div_nat.const_mul (Fintype.card X : ℝ)
      exact h.eventually (gt_mem_nhds εpos)
    obtain ⟨N,hN⟩ := eventually_atTop.1 logsmall
    have below : C - ε < C := by linarith
    have positive : 0 < C-ε := by linarith
    obtain ⟨k,hkN,hk,seed,S,typ,hs,counts,ind,size⟩ :=
      exists_supported_typePacking_above_rate P K positive below τpos N
    have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
    have packingCost : (Fintype.card X : ℝ)*Real.log ((k:ℝ)+1) < (k:ℝ)*ε := by
      have h := hN k hkN
      rw [← mul_div_assoc] at h
      exact ((div_lt_iff₀ hkR).1 h).trans_le (mul_comm _ _).le
    have seedRate : C-2*ε ≤ Real.log S.card/(k:ℝ) := by
      apply (le_div_iff₀ hkR).2
      nlinarith only [size,packingCost]
    have minPos (a : X) (ha : 0 < P.real {a}) : γ ≤ P.real {a} := minMass ⟨a,ha⟩
    have upper := normalizedBlockChromaticEntropy_mul_log_le_seed P K hk minPos
      ηpos.le ηsmall τpos slack seed typ S ⟨seed,hs⟩ counts ind
    rw [mul_div_assoc] at upper
    have scale := mul_le_mul_of_nonneg_left seedRate (sub_nonneg.mpr ηsmall)
    change norm ≤ H + τ*L - (1-η)*(Real.log S.card/(k:ℝ)) at upper
    nlinarith [mul_nonneg ηpos.le εpos.le]
  · have trivial := normalizedBlockChromaticEntropy_mul_log_le_source P K
    change norm ≤ H at trivial
    linarith

/-- Marton's identity for the supported confusability graph of a finite channel. -/
theorem normalizedBlockChromaticEntropy_eq_capacity_form {X Y : Type*}
    [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (P : Measure X) [IsProbabilityMeasure P]
    {K : X → Y → ℝ} (hK : IsRowStochastic K) :
    normalizedBlockChromaticEntropy P K = finiteChannelComplementaryGraphEntropy P K / Real.log 2 :=
  le_antisymm (normalizedBlockChromaticEntropy_le_capacity_form P K)
    (capacity_form_le_normalizedBlockChromaticEntropy P K hK)

/-- The reliable whole-word rate on every diverging sublogarithmic schedule
is complementary graph entropy, expressed in bits per source symbol. -/
theorem finite_side_information_diverging_sublogarithmic_rate {X Y : Type*}
    [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (P : Measure X) [IsProbabilityMeasure P]
    {K : X → Y → ℝ} (hK : IsRowStochastic K) :
    FiniteSideInformationDivergingSublogarithmicRate P hK
      (finiteChannelComplementaryGraphEntropy P K / Real.log 2) :=
  diverging_sublogarithmic_rate_of_marton_reverse P hK (normalizedBlockChromaticEntropy_le_capacity_form P K)

end SublogLookahead.Systems.Logging
