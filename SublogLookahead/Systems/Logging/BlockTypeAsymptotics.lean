module

public import SublogLookahead.Systems.Logging.BlockTypeRateEstimate
public import SublogLookahead.InformationTheory.GraphEntropy.PackingTypicality

@[expose] public section

/-! Asymptotic elimination of the palette and atypical-mass overheads. -/

namespace SublogLookahead.Systems.Logging

open Finset MeasureTheory Filter
open Foundations.Divergence
open Foundations.Sequence (tapeLaw)
open InformationTheory.GraphEntropy (supportedEmpiricalPackingTypical empiricalPackingTypical
  tendsto_empiricalPackingTypical_compl)
open InformationTheory.SourceCoding (atom_iid)
open scoped Topology

theorem tendsto_log_succ_div_nat :
    Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/(n:ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa [Function.comp_def, add_assoc] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hn

private theorem real_atom_pos_of_nonzero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a : Ω) (h : μ {a} ≠ 0) : 0 < μ.real {a} :=
  ENNReal.toReal_pos h (measure_ne_top _ _)

/-- A finite iid source places asymptotically all mass on supported empirical
typical words at every positive tolerance. -/
theorem tendsto_supportedEmpiricalPackingTypical_compl {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n : ℕ => (tapeLaw P n).real (supportedEmpiricalPackingTypical P n τ)ᶜ)
      atTop (𝓝 0) := by
  refine (tendsto_empiricalPackingTypical_compl P hτ).congr fun n => ?_
  have supp : ∀ᵐ w ∂tapeLaw P n, ∀ i, 0 < P.real {w i} := by
    apply ae_iff_of_countable.mpr
    intro w hw i
    have p := real_atom_pos_of_nonzero (tapeLaw P n) w hw
    rw [atom_iid] at p
    by_contra! zero
    have f : P.real {w i} = 0 := le_antisymm zero measureReal_nonneg
    have product : ∏ j, P.real {w j} = 0 := prod_eq_zero (mem_univ i) f
    rw [product] at p
    exact (lt_irrefl _ p)
  apply measureReal_congr
  filter_upwards [supp] with w hw
  change (w ∉ empiricalPackingTypical P n τ) ↔
    (w ∉ empiricalPackingTypical P n τ ∩ {v | ∀ i, 0 < P.real {v i}})
  simp [hw]

/-- Repeating a fixed typical independent set and coloring the resulting
types gives a normalized entropy upper bound with the rate of that seed
packing, reduced by the fraction of letters reserved for padding. -/
theorem normalizedBlockChromaticEntropy_mul_log_le_seed {X Y : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (K : X → Y → ℝ) {k : ℕ} (hk : 0 < k) {γ η τ : ℝ}
    (minMass : ∀ a, 0 < P.real {a} → γ ≤ P.real {a})
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hτ : 0 < τ) (slack : 2*τ ≤ η*γ)
    (seed : Fin k → X) (seedTypical : seed ∈ supportedEmpiricalPackingTypical P k τ)
    (S : Finset (Fin k → X)) (hs : S.Nonempty)
    (counts : ∀ w ∈ S, ∀ a, blockSymbolCount w a = blockSymbolCount seed a)
    (independent : (finiteChannelBlockConfusability P K k).IsIndepSet (S : Set _)) :
    normalizedBlockChromaticEntropy P K * Real.log 2 ≤
      entropy (fun a => P.real {a}) + τ*∑ a, |Real.log (P.real {a})| -
        (1-η)*Real.log S.card/(k:ℝ) := by
  classical
  let : Nonempty X := nonempty_of_isProbabilityMeasure P
  let m := Fintype.card X
  let L := Real.log (S.card : ℝ)
  let A := entropy (fun a => P.real {a}) + τ*∑ a, |Real.log (P.real {a})|
  let δ (n : ℕ) := (tapeLaw P n).real (supportedEmpiricalPackingTypical P n τ)ᶜ
  let base := A - (1-η)*L/(k:ℝ)
  let overhead := 2*Real.log 2 + Real.log (1+Real.log m) + L
  let upper (n : ℕ) := base + ((m:ℝ)+1)*(Real.log ((n:ℝ)+1)/(n:ℝ)) +
    overhead/(n:ℝ) + Real.log m * δ n
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have Lnonneg : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hs.card_pos)
  have δzero : Tendsto δ atTop (𝓝 0) := tendsto_supportedEmpiricalPackingTypical_compl P hτ
  have upperLim : Tendsto upper atTop (𝓝 base) := by
    have seq := (((tendsto_const_nhds (x := base)).add
      (tendsto_log_succ_div_nat.const_mul ((m:ℝ)+1))).add
      (tendsto_const_div_atTop_nhds_zero_nat overhead)).add (δzero.const_mul (Real.log m))
    simpa only [upper,mul_zero,add_zero] using seq
  apply le_of_tendsto_of_tendsto ((tendsto_normalizedBlockChromaticEntropy P K).mul_const (Real.log 2))
    upperLim
  filter_upwards [eventually_gt_atTop (0 : ℕ), (δzero.eventually (gt_mem_nhds zero_lt_one))]
    with n hn rare
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have some : (supportedEmpiricalPackingTypical P n τ).Nonempty := by
    by_contra none
    have empty : supportedEmpiricalPackingTypical P n τ = ∅ := Set.not_nonempty_iff_eq_empty.mp none
    have eq : δ n = 1 := by simp only [δ, empty, Set.compl_empty, probReal_univ]
    change δ n < 1 at rare
    linarith
  let b := ⌊((1-η)*(n:ℝ))/(k:ℝ)⌋₊
  have fits : (b:ℝ)*(k:ℝ) ≤ (1-η)*(n:ℝ) := (le_div_iff₀ hkR).1
    (Nat.floor_le (div_nonneg (mul_nonneg (sub_nonneg.mpr hη') hnR.le) hkR.le))
  have full := blockChromaticEntropy_le_of_nearby_packing P K hk hn minMass hη hτ.le
    slack fits seed seedTypical S hs counts independent some
  have charge : (n:ℝ)*((1-η)*L/(k:ℝ)) ≤ (b:ℝ)*L+L := by
    have floor : ((1-η)*(n:ℝ))/(k:ℝ) < (b:ℝ)+1 := Nat.lt_floor_add_one _
    calc
      _ = (((1-η)*(n:ℝ))/(k:ℝ))*L := by ring
      _ ≤ ((b:ℝ)+1)*L := mul_le_mul_of_nonneg_right floor.le Lnonneg
      _ = _ := by ring
  have raw : blockChromaticEntropy P K n * Real.log 2 ≤ (n:ℝ)*base +
      ((m:ℝ)+1)*Real.log ((n:ℝ)+1) + overhead + (n:ℝ)*(Real.log m * δ n) := by
    dsimp only [base, overhead, A, L, m, δ] at full charge ⊢
    linarith only [full,charge]
  calc
    _ = (blockChromaticEntropy P K n * Real.log 2)/(n:ℝ) := by ring
    _ ≤ ((n:ℝ)*base + ((m:ℝ)+1)*Real.log ((n:ℝ)+1) + overhead +
        (n:ℝ)*(Real.log m * δ n))/(n:ℝ) := div_le_div_of_nonneg_right raw hnR.le
    _ = _ := by dsimp only [upper]; field_simp

end SublogLookahead.Systems.Logging
