module

public import SublogLookahead.InformationTheory.GraphEntropy.DisjunctiveProductPacking
public import SublogLookahead.InformationTheory.GraphEntropy.EmpiricalPackingAverage
public import SublogLookahead.InformationTheory.SourceCoding.ProductCoverCodebook
public import SublogLookahead.Foundations.Probability.Bridges
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Independent-set template codes at the rate of a vertex packing. -/

namespace SublogLookahead.InformationTheory.GraphEntropy

open MeasureTheory Filter Finset
open Foundations.Sequence (tapeLaw)
open Foundations.Decision (mean)
open Foundations.Probability
open InformationTheory.SourceCoding
open scoped Topology

/-- Draw independent-set templates from a packing mixture. At every rate above
its logarithmic loss, deterministic lists cover source words with probability
tending to one. -/
theorem exists_packing_product_covers {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (G : SimpleGraph A) (P : Measure A) [IsProbabilityMeasure P]
    {a : A → ℝ} (ha : a ∈ vertexPolytope G) (pos : ∀ v, 0 < a v) {r : ℝ}
    (rate : loss P a < r) :
    ∃ (J : Type) (S : J → Finset A), (∀ j, G.IsIndepSet (S j : Set A)) ∧
      ∃ book : ∀ n : ℕ, Fin (2^⌈(n : ℝ)*r⌉₊) → Fin n → J,
        Tendsto (fun n => (tapeLaw P n).real {w | ¬ ∃ c, ∀ i, w i ∈ S (book n c i)})
          atTop (𝓝 0) := by
  classical
  obtain ⟨J, jf, p, S, nonneg, total, independent, mixture⟩ := exists_independent_set_mixture ha
  let : Fintype J := jf
  let : MeasurableSpace J := ⊤
  let : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  have hp : IsProbVec p := ⟨nonneg, total⟩
  let Q : Measure J := toMeasure p hp
  have : IsProbabilityMeasure Q := isProbabilityMeasure_toMeasure _
  have coverProb (v : A) : Q.real {j | v ∈ S j} = a v := by
    apply (toMeasure_real hp _).trans
    rw [eventMass_def, mixture]
    exact sum_congr rfl fun j _ => by by_cases h : v ∈ S j <;> simp [indicatorVec, h]
  let H := loss P a
  let f (v : A) := -Real.logb 2 (a v)
  let eps := (r-H)/2
  have heps : 0 < eps := by dsimp [eps, H]; linarith
  let slack := r - (H + eps)
  have hslack : 0 < slack := by dsimp [slack, eps, H]; linarith
  let C := ∑ v, |f v|
  have hC : 0 ≤ C := sum_nonneg fun _ _ => abs_nonneg _
  let tau := eps / (C+1)
  have htau : 0 < tau := by dsimp [tau]; positivity
  have hprod : tau * C ≤ eps := by
    calc
      tau*C ≤ tau*(C+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) htau.le
      _ = eps := div_mul_cancel₀ _ (by positivity)
  let m (n : ℕ) : ℕ := 2^⌈(n : ℝ)*r⌉₊
  have chooseBook (n : ℕ) :
      ∃ book : Fin (m n) → Fin n → J,
        (tapeLaw P n).real {w | ¬ ∃ c, ∀ i, w i ∈ S (book c i)} ≤
          ∑ w : Fin n → A, (tapeLaw P n).real {w} * (1 - ∏ i, a (w i))^(m n) := by
    simpa only [coverProb] using
      exists_product_cover_codebook (tapeLaw P n) Q (fun v j => v ∈ S j) (m n)
  choose book bound using chooseBook
  refine ⟨J, S, independent, book, ?_⟩
  let typical (n : ℕ) := empiricalPackingTypical P n tau
  have atypical := tendsto_empiricalPackingTypical_compl P htau
  let residual (n : ℕ) := Real.exp (-((2 : ℝ)^((n : ℝ)*slack)))
  have residual_zero : Tendsto residual atTop (𝓝 0) := by
    have power : Tendsto (fun n : ℕ => (2 : ℝ)^((n : ℝ)*slack)) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hslack)
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp power)
  have upper (n : ℕ) (hn : 0 < n) :
      (∑ w : Fin n → A, (tapeLaw P n).real {w} * (1 - ∏ i, a (w i))^(m n)) ≤
        (tapeLaw P n).real (typical n)ᶜ + residual n := by
    let hit (w : Fin n → A) := ∏ i, a (w i)
    have hit_range (w : Fin n → A) : 0 ≤ hit w ∧ hit w ≤ 1 :=
      ⟨prod_nonneg (fun i _ => (pos _).le),
        prod_le_one₀ (fun i _ => (pos _).le) (fun i _ => (coordinate_bounds ha _).2)⟩
    have typical_miss (w : Fin n → A) (hw : w ∈ typical n) :
        (1 - hit w)^(m n) ≤ residual n := by
      have hcost : ∑ v, P.real {v} * f v = H := by
        simp only [f, mul_neg, sum_neg_distrib, H, loss, mean]
      have deviation := (abs_sample_cost_sub_mean_le_of_empiricalPackingTypical P f hw).trans hprod
      rw [hcost] at deviation
      have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
      have hsum : ∑ i, f (w i) ≤ (n : ℝ)*(H+eps) := by
        rw [mul_comm]
        apply (div_le_iff₀ hnR).mp
        linarith [(abs_le.mp deviation).2]
      have hpow : hit w = (2:ℝ)^(-∑ i, f (w i)) := by
        simp only [hit, f, sum_neg_distrib, neg_neg]
        rw [Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2)]
        exact prod_congr rfl fun i _ =>
          (Real.rpow_logb (by norm_num) (by norm_num) (pos _)).symm
      have low : (2:ℝ)^(-((n:ℝ)*(H+eps))) ≤ hit w := by
        rw [hpow]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hsum)
      have count : (2:ℝ)^((n:ℝ)*r) ≤ (m n : ℝ) := by
        simp only [m, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      have combined : (2:ℝ)^((n:ℝ)*slack) ≤ (m n : ℝ)*hit w := by
        calc
          _ = (2:ℝ)^((n:ℝ)*r) * (2:ℝ)^(-((n:ℝ)*(H+eps))) := by
            rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
            congr 1
            dsimp [slack]
            ring
          _ ≤ _ := mul_le_mul count low (by positivity) (Nat.cast_nonneg _)
      calc
        _ ≤ (Real.exp (-hit w))^(m n) :=
          pow_le_pow_left₀ (sub_nonneg.mpr (hit_range w).2) (Real.one_sub_le_exp_neg _) _
        _ = Real.exp (-((m n : ℝ)*hit w)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg combined)
    have all_miss (w : Fin n → A) : (1-hit w)^(m n) ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr (hit_range w).2) (sub_le_self _ (hit_range w).1)
    change ∑ w, (tapeLaw P n).real {w} * (1-hit w)^(m n) ≤ _
    calc
      _ ≤ ∑ w, ((if w ∈ (typical n)ᶜ then (tapeLaw P n).real {w} else 0) +
          (tapeLaw P n).real {w} * residual n) := by
        apply sum_le_sum
        intro w _
        by_cases hw : w ∈ typical n
        · simpa [hw] using mul_le_mul_of_nonneg_left (typical_miss w hw) measureReal_nonneg
        · simpa [hw] using (mul_le_of_le_one_right (show 0 ≤ (tapeLaw P n).real {w} from
            measureReal_nonneg) (all_miss w)).trans (le_add_of_nonneg_right
              (mul_nonneg measureReal_nonneg (Real.exp_nonneg _)))
      _ = _ := by
        rw [sum_add_distrib, ← eventMass_def, mass_atoms_eq, ← sum_mul,
          sum_measureReal_singleton, Finset.coe_univ, probReal_univ, one_mul]
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (by
    simpa only [add_zero] using atypical.add residual_zero)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (bound n).trans (upper n hn)

end SublogLookahead.InformationTheory.GraphEntropy
