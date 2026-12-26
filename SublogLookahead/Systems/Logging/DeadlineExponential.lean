module

public import SublogLookahead.InformationTheory.GraphEntropy.EntropyScore
public import SublogLookahead.Systems.Logging.DeadlineScore
public import SublogLookahead.Systems.Logging.DeadlineExponent
public import SublogLookahead.Systems.Logging.FixedDeadlineSupportedRate

@[expose] public section

/-! A strong converse uniform in the decoder delay and in the side channel.

The finite-block comparison with the operational rate is the lossless result of
Weissman and El Gamal (2006), Theorem 6, in its deadline-graph form. -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Foundations.Probability
open Foundations.Sequence (tapeLaw)
open InformationTheory.GraphEntropy

/-- For a gap below the operational rate with the current delay, success
decays exponentially in the number of disjoint windows times the product
overlap floor for one window. The constant depends only on the
support size bound and the rate gap. -/
theorem finite_side_information_deadline_exponential_converse :
    FiniteSideInformationDeadlineExponentialConverse := by
  classical
  intro boundSize gap hgap
  let δ := gap/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L := 1 + Real.log ((boundSize:ℝ) + 1)
  have hL₁ : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by simp))
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL₁
  obtain ⟨J, hJsize⟩ := exists_nat_gt ((L + Real.log 2) / δ)
  have size := ((div_lt_iff₀ hδ).mp hJsize).le
  have hJ : 0 < J := by
    have : 0 < (J : ℝ) := lt_trans (by positivity) hJsize
    exact_mod_cast this
  let D := min 1 (min (Real.log 2 / (2*L)) (δ/L^2))
  have hD : 0 < D := by dsimp [D]; positivity
  have hD₁ : D ≤ 1 := min_le_left _ _
  have charge : 2*D*L ≤ Real.log 2 := by
    have h : D ≤ Real.log 2 / (2*L) := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*L)).mp h]
  have tilt : D*L^2 ≤ δ := by
    have h : D ≤ δ/L^2 := (min_le_right _ _).trans (min_le_right _ _)
    exact (le_div_iff₀ (by positivity)).mp h
  refine ⟨D*δ / (J : ℝ), by positivity, ?_⟩
  intro X _ _ _ P _ support Y _ _ _ K hK β hβ hβ₁ floor n d M _ enc dec hm
  let Q := finiteSourceSupportedLaw P
  have : Nonempty (FiniteSourceSupport P) := nonempty_of_isProbabilityMeasure Q
  let N := (Fintype.card (FiniteSourceSupport P) : ℝ)
  have alphabet : Real.log N ≤ L := by
    have hN : 0 < N := by
      dsimp [N]
      exact_mod_cast Fintype.card_pos (α := FiniteSourceSupport P)
    have cap : Fintype.card (FiniteSourceSupport P) ≤ boundSize := by
      rw [← Nat.card_eq_fintype_card]
      exact support
    have le : N ≤ (boundSize : ℝ) := by
      dsimp [N]
      exact_mod_cast cap
    exact (Real.log_le_log hN (le.trans (le_add_of_nonneg_right zero_le_one))).trans
      (le_add_of_nonneg_left zero_le_one)
  let k := J*(d+1)
  have hk : 0 < k := Nat.mul_pos hJ (Nat.succ_pos d)
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk
  have hdk : d ≤ k := by
    have := Nat.mul_le_mul_right (d+1) (show 1 ≤ J from hJ)
    dsimp [k]
    omega
  let row (x : FiniteSourceSupport P) := K x.val
  have hrow : IsRowStochastic row := fun x => hK x.val
  let G := deadlineGraph k d row
  have full : IsFullSupportMeasure (tapeLaw Q k) := by
    have pos := isFullSupportMeasure_iff_real_pos.mp (finiteSourceSupportedLaw_fullSupport P)
    apply isFullSupportMeasure_iff_real_pos.mpr
    intro v
    rw [measureReal_tapeLaw_singleton, tensor]
    exact Finset.prod_pos fun _ _ => pos _
  obtain ⟨f, hf, pack, loss⟩ := exists_bounded_entropy_score G _ full
  have range (v : Fin k → FiniteSourceSupport P) : f v ∈ Set.Icc 0 ((k:ℝ)*L) := by
    refine ⟨(hf v).1, (hf v).2.trans ?_⟩
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left alphabet (Nat.cast_nonneg k)
  let H := ∑ v, (tapeLaw Q k).real {v} * f v
  have entropy : H ≤ k*L := by
    calc
      H ≤ ∑ v, (tapeLaw Q k).real {v} * (k*L) := Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (range v).2 measureReal_nonneg
      _ = _ := by
        rw [← Finset.sum_mul, (isProbVec_measureReal (tapeLaw Q k)).sum_eq_one, one_mul]
  let R := Real.log 2 * finiteSideInformationFixedLookaheadRate P hK d
  have budget : (k:ℝ)*R ≤ H + (d+1:ℝ)*L := by
    have upper := (fixedDeadline_supportedGraph_rate_bounds P hK hk hdk).2
    change finiteSideInformationFixedLookaheadRate P hK d ≤
      graphEntropy G (tapeLaw Q k) / (k:ℝ) + (d:ℝ)*Real.logb 2 N / (k:ℝ) at upper
    rw [← add_div] at upper
    calc
      _ = Real.log 2 * (finiteSideInformationFixedLookaheadRate P hK d * k) := by
        dsimp [R]
        ring
      _ ≤ Real.log 2 * (graphEntropy G (tapeLaw Q k) + d*Real.logb 2 N) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hkr).mp upper) h2.le
      _ = Real.log 2 * graphEntropy G (tapeLaw Q k) + d*Real.log N := by
        rw [Real.logb]
        field_simp
      _ ≤ _ := by
        change Real.log 2 * graphEntropy G (tapeLaw Q k) ≤ H + 1 at loss
        linarith only [loss, hL₁, mul_le_mul_of_nonneg_left alphabet (Nat.cast_nonneg d)]
  have rate : Real.log (Fintype.card M) ≤ (n:ℝ)*(R-4*δ) := by
    rw [show 4*δ = gap by dsimp [δ]; ring]
    exact hm
  obtain ⟨ha, small, bound⟩ := DeadlineMoment.uniform_exponent_le (d := d) (k := k)
    rfl hJ hL hδ size hD hD₁ charge tilt (pow_pos hβ (d+1))
    (pow_le_one₀ hβ.le hβ₁) entropy budget rate
  let i : FiniteSourceSupport P ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
  let g := Function.invFun i
  let en (s : Fin n → FiniteSourceSupport P) := enc (fun j => i (s j))
  let de : FiniteSideInformationDecoder n d M (FiniteSourceSupport P) Y :=
    fun m j y => g (dec m j y)
  refine (finiteSideInformationBlockSuccess_relabel_le Q P i (finiteSourceSupportedLaw_map P)
    g (Function.leftInverse_invFun i.injective) hK hrow enc dec).trans ?_
  exact (finiteSideInformationBlockSuccess_le_score Q hrow hβ.le hβ₁
    (fun x x' => floor _ _ x.property x'.property) en de ha small f range pack).trans bound

end SublogLookahead.Systems.Logging
