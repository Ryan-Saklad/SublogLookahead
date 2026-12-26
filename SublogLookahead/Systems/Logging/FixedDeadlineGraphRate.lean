module

public import SublogLookahead.Systems.Logging.FixedDeadlinePacking
public import SublogLookahead.Systems.Logging.LookaheadPackingStrongConverse
public import SublogLookahead.Systems.Logging.ChunkColorRecovery
public import SublogLookahead.InformationTheory.SourceCoding.ConditionalAEP
public import SublogLookahead.InformationTheory.GraphEntropy.PackingDualCertificate
public import SublogLookahead.InformationTheory.GraphEntropy.EmpiricalPackingAverage

@[expose] public section

/-! A graph-entropy lower bound on reliable fixed-lookahead coding.

This is the lower bound in Weissman and El Gamal, “Source Coding with Limited
Look-Ahead Side Information at the Decoder” (2006), Theorem 6, expressed using
the graph of conflicting interior deadlines. -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Filter Finset Foundations.Probability
open Foundations.Decision (mean)
open Foundations.Sequence (tapeLaw)
open InformationTheory.GraphEntropy
open InformationTheory.SourceCoding (atom_iid)
open scoped Topology

set_option maxHeartbeats 1000000 in
/-- A packing whose source-mass ratios satisfy the independent-set inequalities
gives a lower bound on the reliable rate of a fixed-deadline code. -/
private theorem fixedDeadline_packing_rate_lower
    {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure X) [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K)
    {β : ℝ} (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (floor : ∀ x x', (∃ y, 0 < K x y ∧ 0 < K x' y) → β ≤ massOverlap (K x) (K x'))
    {k : ℕ} (hk : 0 < k) (d : ℕ) (a : (Fin k → X) → ℝ)
    (pos : ∀ v, 0 < a v)
    (pack : ∀ T : Finset (Fin k → X), (deadlineGraph k d K).IsIndepSet (T : Set _) →
      ∑ v ∈ T, (tapeLaw P k).real {v} / a v ≤ 1) :
    FiniteSideInformationFixedLookaheadRateLowerBound P hK d
      (loss (tapeLaw P k) a / (k : ℝ)) := by
  classical
  intro M _ enc dec R rate reliable
  by_contra! insuf
  let μ := tapeLaw P k
  let H := loss μ a
  let f (v : Fin k → X) := -Real.logb 2 (a v)
  let delta := (H-(k:ℝ)*R)/2
  let drift := (H-delta)/(k:ℝ)-R
  let weight (v : Fin k → X) := μ.real {v} / a v
  have hw (v : Fin k → X) : 0 ≤ weight v := div_nonneg measureReal_nonneg (pos v).le
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have gap : (k : ℝ)*R < H := by
    simpa [H, μ, mul_comm] using (lt_div_iff₀ hkR).1 insuf
  have hd : 0 < delta := by dsimp [delta]; linarith
  have hDrift : 0 < drift := by
    dsimp [drift]
    apply sub_pos.mpr
    apply (lt_div_iff₀ hkR).2
    dsimp [delta]
    linarith
  let C := ∑ v, |f v|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let tau := delta/(C+1)
  have hTau : 0 < tau := by dsimp [tau]; positivity
  have hTauC : tau*C ≤ delta := by
    calc
      tau*C ≤ tau*(C+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) hTau.le
      _ = delta := div_mul_cancel₀ _ (by positivity)
  let B (n : ℕ) := n/k
  let typical (n : ℕ) := empiricalPackingTypical μ (B n) tau
  let A (n : ℕ) : Set (Fin n → X) := (fun s => replayChunk (k := k) s) ⁻¹' typical n
  have atypical : Tendsto (fun n => (tapeLaw P n).real (A n)ᶜ) atTop (𝓝 0) := by
    refine ((tendsto_empiricalPackingTypical_compl μ hTau).comp
      (Nat.tendsto_div_const_atTop hk.ne')).congr ?_
    intro n
    change (tapeLaw μ (B n)).real (typical n)ᶜ = _
    rw [← map_replayChunks P n k, map_measureReal_apply (measurable_of_finite _)
      (Set.toFinite _).measurableSet]
    rfl
  have fMean : ∑ v, μ.real {v} * f v = H := by
    simp only [f, mul_neg, Finset.sum_neg_distrib, H, loss, mean]
  have atomBound (n : ℕ) (hn : 0 < B n) (s : Fin n → X) (hs : s ∈ A n) :
      (tapeLaw P n).real {s} ≤ (2 : ℝ)^(-((B n : ℕ) : ℝ)*(H-delta)) *
        ∏ b : Fin (B n), weight (replayChunk s b) := by
    let blocks (b : Fin (B n)) := replayChunk s b
    have hB : 0 < (B n : ℝ) := by exact_mod_cast hn
    have spend := (abs_sample_cost_sub_mean_le_of_empiricalPackingTypical μ f hs).trans hTauC
    rw [fMean] at spend
    have small : (B n : ℝ)*(H-delta) ≤ ∑ b, f (blocks b) := by
      rw [mul_comm]
      exact (le_div_iff₀ hB).mp (by linarith [(abs_le.mp spend).1])
    have exp : (∏ b, a (blocks b)) = (2 : ℝ)^(-(∑ b, f (blocks b))) := by
      simp only [f, Finset.sum_neg_distrib, neg_neg]
      rw [Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2)]
      exact Finset.prod_congr rfl fun b _ =>
        (Real.rpow_logb (by norm_num) (by norm_num) (pos _)).symm
    have sourceAtom : (tapeLaw P n).real {s} ≤ (tapeLaw μ (B n)).real {blocks} := by
      rw [← map_replayChunks P n k, map_measureReal_apply (measurable_of_finite _)
        (measurableSet_singleton _)]
      exact measureReal_mono (by simp [blocks, Set.singleton_subset_iff]) (measure_ne_top _ _)
    calc
      _ ≤ (tapeLaw μ (B n)).real {blocks} := sourceAtom
      _ = (∏ b, a (blocks b)) * ∏ b, weight (blocks b) := by
        rw [atom_iid, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun b _ =>
          (mul_div_cancel₀ _ (pos _).ne').symm
      _ ≤ _ := by
        rw [exp]
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun b _ => hw _)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith
  let cap (n : ℕ) := (2:ℝ)^(-((B n : ℕ) : ℝ)*(H-delta))
  let budget (n : ℕ) := cap n * ((Fintype.card (M n) : ℝ)*(Fintype.card X : ℝ)^(n%k))
  let ceiling := (2:ℝ) ^ |H-delta| * (Fintype.card X : ℝ)^k
  let ratio := (2:ℝ)^(-drift)
  have ratio_lt : ratio < 1 := by
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr hDrift)
  have geom : Tendsto (fun n : ℕ => ceiling*ratio^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ ratio by positivity) ratio_lt).const_mul ceiling
  have vanishes : Tendsto budget atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by dsimp [budget, cap]; positivity) ?_ geom
    filter_upwards [rate] with n hn
    have : Nonempty X := nonempty_of_isProbabilityMeasure P
    have Xone : 1 ≤ (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos (α := X)
    have tail : (Fintype.card X : ℝ)^(n%k) ≤ (Fintype.card X : ℝ)^k :=
      pow_le_pow_right₀ Xone (Nat.mod_lt n hk).le
    have rem : (B n : ℝ)*(k:ℝ) + (n%k : ℕ) = n := by
      have h : B n * k + n%k = n := by simpa [B, Nat.mul_comm] using Nat.div_add_mod n k
      exact_mod_cast h
    have remMass : ((n%k : ℕ) : ℝ)/(k:ℝ) ≤ 1 := (div_le_one hkR).mpr
      (by exact_mod_cast (Nat.mod_lt n hk).le)
    have shift : (n : ℝ)*R - (B n : ℝ)*(H-delta) ≤ |H-delta| - n*drift := by
      have eq : (n : ℝ)*R - (B n : ℝ)*(H-delta) =
          (((n%k : ℕ) : ℝ)/(k:ℝ))*(H-delta) - n*drift := by
        dsimp [drift]
        field_simp [hkR.ne']
        nlinarith [mul_left_comm (B n : ℝ) (k:ℝ) (H-delta),
          congrArg (· * (H-delta)) rem]
      rw [eq]
      have hb : (((n%k : ℕ) : ℝ)/(k:ℝ))*(H-delta) ≤ |H-delta| :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg (Nat.cast_nonneg _) hkR.le)).trans
          (mul_le_of_le_one_left (abs_nonneg _) remMass)
      linarith
    calc
      budget n ≤ cap n*((2:ℝ)^((n:ℝ)*R)*(Fintype.card X : ℝ)^k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hn tail (by positivity) (by positivity))
          (show 0 ≤ cap n by dsimp [cap]; positivity)
      _ = (2:ℝ)^((n:ℝ)*R-(B n:ℝ)*(H-delta))*(Fintype.card X : ℝ)^k := by
        dsimp [cap]
        rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        congr 1
        ring_nf
      _ ≤ (2:ℝ)^(|H-delta|-(n:ℝ)*drift)*(Fintype.card X : ℝ)^k :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) shift) (by positivity)
      _ = ceiling*ratio^n := by
        dsimp [ceiling, ratio]
        have pow_eq : (2:ℝ)^(-((n:ℝ)*drift)) = ((2:ℝ)^(-drift))^n := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
          congr 1
          ring
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0:ℝ) < 2), pow_eq]
        ring
  have limLeft := ((tendsto_const_nhds (x := (1:ℝ))).sub atypical).sub vanishes
  have limRight :=
    ((tendsto_const_nhds (x := (1:ℝ))).sub reliable).div_const (β^k/2)
  have compare : ∀ᶠ n : ℕ in atTop,
      1-(tapeLaw P n).real (A n)ᶜ-budget n ≤
        (1-finiteSideInformationBlockSuccess P hK (enc n) (dec n))/(β^k/2) := by
    have eventuallyBlock : ∀ᶠ n : ℕ in atTop, 0 < B n :=
      (Nat.tendsto_div_const_atTop hk.ne').eventually (eventually_gt_atTop 0)
    filter_upwards [eventuallyBlock] with n hn
    exact fixedDeadline_success_le_of_word_mass P hK hβ hβ₁ floor (enc n) (dec n)
      weight hw pack (show 0 ≤ cap n by dsimp [cap]; positivity) (atomBound n hn)
  have impossible := le_of_tendsto_of_tendsto limLeft limRight compare
  norm_num at impossible


/-- A graph-entropy lower bound for every finite interior deadline block. -/
theorem fixedDeadline_graphEntropy_rate_lower
    {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure X) [IsProbabilityMeasure P] (hP : IsFullSupportMeasure P)
    {K : X → Y → ℝ} (hK : IsRowStochastic K)
    {k : ℕ} (hk : 0 < k) (d : ℕ) :
    FiniteSideInformationFixedLookaheadRateLowerBound P hK d
      (graphEntropy (deadlineGraph k d K) (tapeLaw P k) / (k : ℝ)) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure P
  obtain ⟨β, hβ, hβ₁, floor⟩ := exists_positive_row_overlap_floor hK
  have pos : IsFullSupportMeasure (tapeLaw P k) := by
    apply isFullSupportMeasure_iff_real_pos.mpr
    intro v
    rw [atom_iid]
    exact Finset.prod_pos fun i _ => isFullSupportMeasure_iff_real_pos.mp hP (v i)
  obtain ⟨a, ah, ap, opt⟩ := entropy_attained (deadlineGraph k d K) (tapeLaw P k) pos
  have pack (T : Finset (Fin k → X)) (hT : (deadlineGraph k d K).IsIndepSet (T : Set _)) :
      ∑ v ∈ T, (tapeLaw P k).real {v} / a v ≤ 1 :=
    entropy_packing_independent_weight_le_one _ _ ah ap opt T hT
  simpa only [opt] using fixedDeadline_packing_rate_lower P hK hβ hβ₁ floor hk d a ap pack

end SublogLookahead.Systems.Logging
