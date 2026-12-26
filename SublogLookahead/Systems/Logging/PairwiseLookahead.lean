module

public import SublogLookahead.Systems.Logging.PairwiseLookaheadFinite
public import SublogLookahead.Systems.Logging.BlockwisePrefixPrediction
public import SublogLookahead.Systems.Logging.NonconfusableSideInformation
public import SublogLookahead.Systems.Logging.SublogarithmicGrowth
public import SublogLookahead.InformationTheory.SourceCoding.SideInfoAchievability
import SublogLookahead.Foundations.Analysis.ElementaryBounds

@[expose] public section

/-! The sublogarithmic lookahead criterion for a finite source's confusability graph. -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Filter
open Foundations.Divergence (entropyBits)
open InformationTheory.SourceCoding (Bins bins_rate)
open scoped Topology

private theorem replay_block_count_bounds (n L : ℕ) (hL : 0 < L) :
    (n / L : ℕ) ≤ (n : ℝ) / (L : ℝ) ∧
      (n : ℝ) / (L : ℝ) ≤ (n / L : ℕ) + 1 := by
  have hLp : 0 < (L : ℝ) := by exact_mod_cast hL
  constructor
  · apply (le_div_iff₀ hLp).2
    exact_mod_cast Nat.div_mul_le_self n L
  · apply (div_le_iff₀ hLp).2
    have eq : ((n % L : ℕ) : ℝ) + (L : ℝ) * ((n / L : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mod_add_div n L
    have lt : ((n % L : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast Nat.mod_lt _ hL
    nlinarith

universe u v w

/-- For a complete supported confusability graph, exact block success tends to
zero below source entropy when deadline lookahead grows sublogarithmically. -/
theorem finiteSideInformationPairwiseSublogarithmicConverse :
    FiniteSideInformationPairwiseSublogarithmicConverse.{u,v,w} := by
  classical
  intro X Y _ _ _ _ _ _ P _ K hK complete d hd M _ enc dec r hr card
  obtain ⟨β, hβ, hb1, uniform⟩ := exists_supported_row_overlap P hK complete
  have counting : BlockwisePrefixPredictionEntropyBound.{u,w} := blockwisePrefixPredictionEntropyBound
  obtain ⟨δ, hδ, e, he, few⟩ := counting P hr
  have : Nonempty X := nonempty_of_isProbabilityMeasure P
  let l := Real.logb 2 (Fintype.card X)
  have hl : 0 ≤ l := Real.logb_nonneg (by norm_num)
    (by exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := X)))
  let α := δ / (4*(l+1))
  have ha : 0 < α := by dsimp [α]; positivity
  have hal : α*l ≤ δ/4 := by
    dsimp [α]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < 4*(l+1) by positivity)).2
    nlinarith
  obtain ⟨C, hc⟩ := exists_nat_gt (4*(1+l)/δ + 1)
  have hc1 : 0 < C := by
    have h : 0 < (C : ℝ) := lt_trans (by positivity) hc
    exact_mod_cast h
  have hC : (1+l)/(C : ℝ) ≤ δ/4 := by
    apply (div_le_iff₀ (show 0 < (C : ℝ) by exact_mod_cast hc1)).2
    have h := (div_lt_iff₀ hδ).mp (lt_trans (lt_add_one _) hc)
    nlinarith
  let early (n : ℕ) := (d n+1)*C
  let L (n : ℕ) := early n + d n
  let m (n : ℕ) := n / L n
  let k (n : ℕ) := ⌊α * (m n : ℝ)⌋₊
  let d' (n : ℕ) := L n - 1
  have hL (n : ℕ) : 0 < L n := by dsimp [L, early]; positivity
  have hd'L (n : ℕ) : d' n + 1 = L n := by dsimp [d']; have := hL n; omega
  have logs : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have constant : Tendsto (fun n : ℕ => (C : ℝ) / Real.log n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp logs).const_mul (C : ℝ)
  have ratioL : Tendsto (fun n : ℕ => (L n : ℝ) / Real.log n) atTop (𝓝 0) := by
    have q : Tendsto (fun n : ℕ => ((C : ℝ) + 1) * ((d n : ℝ) / Real.log n) +
        (C : ℝ) / Real.log n) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (hd.const_mul ((C : ℝ) + 1)).add constant
    refine q.congr (fun n => ?_)
    dsimp [L, early]
    push_cast
    ring
  have ratioD : Tendsto (fun n : ℕ => (d' n : ℝ) / Real.log n) atTop (𝓝 0) := by
    have q : Tendsto (fun n : ℕ => (L n : ℝ) / Real.log n - (Real.log n)⁻¹) atTop (𝓝 0) := by
      simpa only [sub_zero, Function.comp_def] using ratioL.sub (tendsto_inv_atTop_zero.comp logs)
    refine q.congr (fun n => ?_)
    have eq : (d' n : ℝ) + 1 = (L n : ℝ) := by exact_mod_cast hd'L n
    rw [← eq, add_div, one_div]
    ring
  have ratioN : Tendsto (fun n : ℕ => (L n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have q : Tendsto (fun n : ℕ => ((L n : ℝ) / Real.log n) *
        (Real.log n / (n : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using ratioL.mul
        SublogLookahead.Foundations.Analysis.tendsto_log_natCast_div_natCast
    refine q.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have log_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
    rw [← mul_div_assoc, div_mul_cancel₀ _ log_ne]
  let eff (n : ℕ) := (m n : ℝ) * β^(L n)
  have grow : Tendsto (fun n : ℕ => (n : ℝ) * β^(L n) / (L n : ℝ)) atTop atTop := by
    simpa only [hd'L] using refresh_windows_diverge_of_sublogarithmic hβ hb1 d' ratioD
  have growEff : Tendsto eff atTop atTop := by
    have lower (n : ℕ) : (n : ℝ) * β^(L n) / (L n : ℝ) - 1 ≤ eff n := by
      have q := mul_le_mul_of_nonneg_right (replay_block_count_bounds n (L n) (hL n)).2
        (pow_nonneg hβ.le (L n))
      rw [add_mul, one_mul] at q
      have hdiv : (n : ℝ) / (L n : ℝ) * β^(L n) =
          (n : ℝ) * β^(L n) / (L n : ℝ) := by ring
      rw [hdiv] at q
      dsimp [eff,m]
      linarith [pow_le_one₀ hβ.le hb1 (n := L n)]
    apply tendsto_atTop_mono lower
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ _ grow
  have growM : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hβ.le hb1))
      growEff
  have eventuallyK : ∀ᶠ n : ℕ in atTop, α * (m n : ℝ) / 2 ≤ (k n : ℝ) ∧ 0 < k n := by
    rw [tendsto_atTop] at growM
    filter_upwards [growM (2/α)] with n hn
    have a2 : 2 ≤ α * (m n : ℝ) := by
      have := (div_le_iff₀ ha).mp hn
      linarith
    have fl : α * (m n : ℝ) < (k n : ℝ)+1 := Nat.lt_floor_add_one _
    have bend : α * (m n : ℝ) / 2 ≤ (k n : ℝ) := by linarith
    refine ⟨bend, ?_⟩
    exact_mod_cast (show 0 < (k n : ℝ) by linarith)
  have expGrow : Tendsto (fun n : ℕ => β^(L n) * (k n : ℝ) / 2) atTop atTop := by
    have lower : Tendsto (fun n : ℕ => (α/4) * eff n) atTop atTop :=
      growEff.const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' _ ?_ lower
    filter_upwards [eventuallyK] with n hn
    have h := mul_le_mul_of_nonneg_left hn.1 (pow_nonneg hβ.le (L n))
    dsimp [eff]
    linarith only [h]
  have expZero : Tendsto (fun n : ℕ => Real.exp (-(β^(L n) * (k n : ℝ) / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp expGrow)
  have varianceZero : Tendsto (fun n : ℕ => (m n : ℝ) / ((k n : ℝ)/2)^2) atTop (𝓝 0) := by
    have vanishes : Tendsto (fun n : ℕ => 16 / (α^2 * (m n : ℝ))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp (growM.const_mul_atTop (by positivity : 0 < α^2))).const_mul (16:ℝ)
    refine squeeze_zero' (Eventually.of_forall (fun n => by positivity)) ?_ vanishes
    filter_upwards [eventuallyK] with n hn
    have hm : 0 < (m n : ℝ) := by
      by_contra! h
      have zero : m n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast h)
      have hk0 : k n = 0 := by simp [k, zero]
      omega
    have hkpos : 0 < (k n : ℝ) := by exact_mod_cast hn.2
    apply (div_le_div_iff₀ (show 0 < ((k n : ℝ)/2)^2 by positivity)
      (show 0 < α^2 * (m n : ℝ) by positivity)).2
    have hsq := pow_le_pow_left₀ (show 0 ≤ (α * (m n : ℝ))/2 by positivity) hn.1 2
    calc
      (m n : ℝ) * (α^2 * (m n : ℝ)) = 4 * ((α * (m n : ℝ))/2)^2 := by ring
      _ ≤ 4 * (k n : ℝ)^2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = 16 * ((k n : ℝ)/2)^2 := by ring
  have budget : ∀ᶠ n : ℕ in atTop, (m n : ℝ) +
      (((m n * d n + n % L n + early n * k n : ℕ) : ℝ)) * l ≤ δ*n := by
    have tailLimit : Tendsto (fun n : ℕ => ((L n : ℝ) / (n : ℝ)) * l) atTop (𝓝 0) := by
      simpa only [zero_mul] using ratioN.mul_const l
    have tail := tailLimit.eventually (Iio_mem_nhds (div_pos hδ (by norm_num : (0 : ℝ) < 4)))
    filter_upwards [tail, eventually_gt_atTop 0] with n hn hnp
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast hnp
    have cpos : 0 < (C : ℝ) := by exact_mod_cast hc1
    have nm : m n * L n ≤ n := Nat.div_mul_le_self _ _
    have mc' : m n * C ≤ n := by
      apply le_trans _ nm
      exact Nat.mul_le_mul_left _ (by dsimp [L,early]; nlinarith)
    have dc' : (m n * d n) * C ≤ n := by
      rw [Nat.mul_assoc]
      apply le_trans _ nm
      exact Nat.mul_le_mul_left _ (by dsimp [L,early]; nlinarith)
    have mc : (m n : ℝ) ≤ n / C := (le_div_iff₀ cpos).2 (by exact_mod_cast mc')
    have dc : ((m n * d n : ℕ) : ℝ) ≤ n / C := (le_div_iff₀ cpos).2 (by exact_mod_cast dc')
    have lc : (early n : ℝ) * (m n : ℝ) ≤ n := by
      exact_mod_cast (show early n * m n ≤ n by
        rw [Nat.mul_comm]
        exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans nm)
    have ek : ((early n * k n : ℕ) : ℝ) ≤ α * n := by
      push_cast
      apply (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ α * (m n : ℝ)))
        (Nat.cast_nonneg _)).trans
      rw [← mul_assoc, mul_comm (early n : ℝ) α, mul_assoc]
      exact mul_le_mul_of_nonneg_left lc ha.le
    have rem : ((n % L n : ℕ) : ℝ) * l ≤ (δ/4) * n := by
      have hrem : ((n % L n : ℕ) : ℝ) ≤ (L n : ℝ) :=
        by exact_mod_cast (Nat.mod_lt n (hL n)).le
      apply (mul_le_mul_of_nonneg_right hrem hl).trans
      apply (div_le_iff₀ hnpos).mp
      rw [← div_mul_eq_mul_div]
      exact hn.le
    have hs : (m n : ℝ) + ((m n * d n : ℕ) : ℝ) * l ≤ ((1+l)/C) * n := by
      apply (add_le_add mc (mul_le_mul_of_nonneg_right dc hl)).trans
      ring_nf
      rfl
    have hs' := hs.trans (mul_le_mul_of_nonneg_right hC hnpos.le)
    have hk' : ((early n * k n : ℕ) : ℝ) * l ≤ (δ/4) * n := by
      have h := (mul_le_mul_of_nonneg_right ek hl).trans_eq (mul_right_comm α n l)
      exact h.trans (mul_le_mul_of_nonneg_right hal hnpos.le)
    push_cast at *
    linarith only [hs', rem, hk', mul_nonneg hδ.le hnpos.le]
  have errorZero := (he.add varianceZero).add expZero
  refine squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ (by simpa using errorZero)
  filter_upwards [card, budget, eventuallyK] with n hn hb hnk
  apply pairwise_finite_replay_bound P hK hβ.le uniform hnk.2 (enc n) (dec n)
  intro predict
  exact few (replayChunkSplit n (early n) (d n) X) (enc n) predict (k n) hn hb

/-- Below-entropy savings at any sublogarithmic schedule are equivalent to a
missing edge of the supported confusability graph. -/
theorem finiteSideInformationPairwiseSublogarithmicCriterion :
    FiniteSideInformationPairwiseSublogarithmicCriterion.{u,v} := by
  classical
  intro X Y _ _ _ _ _ _ P _ K hK d hd
  constructor
  · intro hn
    obtain ⟨a,ha⟩ := not_forall.mp hn
    obtain ⟨b,hb⟩ := not_forall.mp ha
    have pa : 0 < P.real {a} := by by_contra h; exact hb (fun hp _ => (h hp).elim)
    have pb : 0 < P.real {b} := by by_contra h; exact hb (fun _ hp => (h hp).elim)
    have disj (y : Y) (hy : 0 < K a y) (hz : 0 < K b y) : False :=
      hb (fun _ _ => ⟨y, hy, hz⟩)
    have neq : a ≠ b := by
      rintro rfl
      obtain ⟨y, hy⟩ := (hK.row a).exists_pos
      exact disj y hy hy
    obtain ⟨r,h0,hr,enc,zero,hzero⟩ := finiteSideInformationNonconfusableAchievability P hK
      neq pa pb disj
    let dec (n : ℕ) : FiniteSideInformationDecoder n (d n) (Bins n r) X Y :=
      fun msg i y => zero n msg i (fun j h => y j (by omega))
    exact ⟨r,h0,hr,enc,dec, by simpa [finiteSideInformationBlockSuccess, dec] using hzero⟩
  · rintro ⟨r,h0,hr,enc,dec,hlim⟩ complete
    let R := (r + entropyBits (fun x => P.real {x}))/2
    have hrR : r < R := by dsimp [R]; linarith
    have hRH : R < entropyBits (fun x => P.real {x}) := by dsimp [R]; linarith
    have hz := finiteSideInformationPairwiseSublogarithmicConverse.{u,v,0} P hK complete d hd
      (Bins · r) enc dec R hRH (bins_rate h0 hrR)
    exact zero_ne_one (tendsto_nhds_unique hz hlim)

end SublogLookahead.Systems.Logging
