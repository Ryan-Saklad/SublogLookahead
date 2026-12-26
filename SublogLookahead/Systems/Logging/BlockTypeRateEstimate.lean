module

public import SublogLookahead.Systems.Logging.BlockTypeEntropy
public import SublogLookahead.Systems.Logging.BlockTypePackingRate

@[expose] public section

/-! The finite coloring entropy bound from one large typical seed packing. -/

namespace SublogLookahead.Systems.Logging

open Finset MeasureTheory
open Foundations.Divergence
open Foundations.Sequence (tapeLaw)
open InformationTheory.GraphEntropy (supportedEmpiricalPackingTypical)

/-- Padding, permutation covers and type tags bound the full block coloring
entropy. The exceptional mass is the same supported typicality event used in
the packing capacity. All terms in this bound are in nats. -/
theorem blockChromaticEntropy_le_of_nearby_packing {X Y : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (K : X → Y → ℝ) {b k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {γ η τ : ℝ} (minMass : ∀ a, 0 < P.real {a} → γ ≤ P.real {a})
    (hη : 0 ≤ η) (hτ : 0 ≤ τ) (slack : 2*τ ≤ η*γ) (fits : (b:ℝ)*(k:ℝ) ≤ (1-η)*(n:ℝ))
    (seed : Fin k → X) (seedTypical : seed ∈ supportedEmpiricalPackingTypical P k τ)
    (S : Finset (Fin k → X)) (hs : S.Nonempty)
    (counts : ∀ w ∈ S, ∀ a, blockSymbolCount w a = blockSymbolCount seed a)
    (independent : (finiteChannelBlockConfusability P K k).IsIndepSet (S : Set _))
    (someTypical : (supportedEmpiricalPackingTypical P n τ).Nonempty) :
    blockChromaticEntropy P K n * Real.log 2 ≤
      (n:ℝ)*(entropy (fun a => P.real {a}) + τ*∑ a, |Real.log (P.real {a})|) -
        (b:ℝ)*Real.log S.card + ((Fintype.card X : ℝ)+1)*Real.log ((n:ℝ)+1) +
        (2*Real.log 2 + Real.log (1+Real.log (Fintype.card X))) +
        ((n:ℝ)*Real.log (Fintype.card X))*(tapeLaw P n).real (supportedEmpiricalPackingTypical P n τ)ᶜ := by
  classical
  let : Nonempty X := nonempty_of_isProbabilityMeasure P
  let good := supportedEmpiricalPackingTypical P n τ
  let m := Fintype.card X
  let A := entropy (fun a => P.real {a}) + τ*∑ a, |Real.log (P.real {a})|
  let score := (n:ℝ)*A - (b:ℝ)*Real.log S.card
  let target := Real.exp score * (1+(n:ℝ)*Real.log m)
  let M := ⌈target⌉₊
  let G := finiteChannelBlockConfusability P K n
  have m1 : 1 ≤ (m:ℝ) := by exact_mod_cast Fintype.card_pos
  have lm : 0 ≤ Real.log m := Real.log_nonneg m1
  have spos : 0 < (S.card:ℝ) := by exact_mod_cast hs.card_pos
  have target0 : 0 ≤ target := mul_nonneg (Real.exp_nonneg _) (by positivity)
  have expScore : Real.exp score = Real.exp ((n:ℝ)*A)/(S.card:ℝ)^b := by
    have packing : Real.exp ((b:ℝ)*Real.log S.card) = (S.card:ℝ)^b := by
      rw [Real.exp_nat_mul, Real.exp_log spos]
    dsimp only [score]
    rw [Real.exp_sub, packing]
  have packs (w : good) : ∃ T : Finset (blockTypeClass w.val), T.card = S.card^b ∧
      (G.induce (blockTypeClass w.val)).IsIndepSet (T : Set _) := by
    obtain ⟨U,card,typ,ind⟩ := exists_typePacking_of_nearby_type P K hk hn minMass
      hη hτ slack fits seed seedTypical w.val w.2 S counts independent
    let f : (↑U : Set _) ↪ blockTypeClass w.val :=
      ⟨fun z => ⟨z.val,typ z.val z.2⟩,fun u v eq =>
        Subtype.ext (congrArg (fun z : blockTypeClass w.val => z.val) eq)⟩
    refine ⟨U.attach.map f,by simpa using card,?_⟩
    rintro _ hu _ hv hne edge
    obtain ⟨u,_,rfl⟩ := mem_map.1 hu
    obtain ⟨v,_,rfl⟩ := mem_map.1 hv
    exact ind u.2 v.2 (fun eq => hne (congrArg f (Subtype.ext eq))) edge
  have boundType (w : good) : (Nat.card (blockTypeClass w.val) : ℝ) ≤ Real.exp ((n:ℝ)*A) :=
    card_blockTypeClass_le_exp_entropy P hn w.2
  have ratio1 : 1 ≤ Real.exp score := by
    obtain ⟨w,hw⟩ := someTypical
    obtain ⟨T,card,_⟩ := packs ⟨w,hw⟩
    have bound : ((S.card:ℝ)^b) ≤ (Nat.card (blockTypeClass w) : ℝ) := by
      rw [← Nat.cast_pow, ← card, Nat.card_eq_fintype_card]
      exact_mod_cast T.card_le_univ
    rw [expScore]
    exact (le_div_iff₀ (pow_pos spos _)).2 (by simpa using bound.trans (boundType ⟨w,hw⟩))
  have target1 : 1 ≤ target := one_le_mul_of_one_le_of_one_le ratio1
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) lm))
  have Mpos : 0 < M := by
    have h := target1.trans (Nat.le_ceil target)
    exact_mod_cast h
  have perType (w : good) : Nonempty ((G.induce (blockTypeClass w.val)).Coloring (Fin M)) := by
    obtain ⟨T,card,ind⟩ := packs w
    have tpos : T.Nonempty := card_pos.1 (by rw [card]; exact pow_pos hs.card_pos _)
    obtain ⟨c⟩ := exists_blockType_coloring_of_packing P K w.val T tpos ind
    let N := Nat.card (blockTypeClass w.val)
    have Npos : 0 < (N:ℝ) := by
      have h : T.card ≤ N := by
        dsimp only [N]
        rw [Nat.card_eq_fintype_card]
        exact T.card_le_univ
      exact_mod_cast tpos.card_pos.trans_le h
    have hwsize : (N:ℝ) ≤ (m:ℝ)^n := by
      have h := Fintype.card_le_of_injective (Subtype.val : blockTypeClass w.val → Fin n → X)
        Subtype.val_injective
      simp only [Fintype.card_fun, Fintype.card_fin] at h
      rw [show N = Fintype.card (blockTypeClass w.val) from Nat.card_eq_fintype_card]
      exact_mod_cast h
    have logbound : Real.log N ≤ (n:ℝ)*Real.log m := by
      rw [← Real.log_pow]
      exact Real.log_le_log Npos hwsize
    have ratio : (N:ℝ)/(T.card:ℝ) ≤ Real.exp score := by
      rw [expScore, card, Nat.cast_pow]
      exact div_le_div_of_nonneg_right (boundType w) (by positivity)
    have p : 0 ≤ 1+Real.log (N:ℝ) := by
      have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 0 < N by exact_mod_cast Npos)
      linarith [Real.log_nonneg hN]
    have hpal : ⌈((N:ℝ)/T.card)*(1+Real.log N)⌉₊ ≤ M :=
      Nat.ceil_mono (mul_le_mul ratio (add_le_add_right logbound _) p (Real.exp_nonneg _))
    let embed := Fin.castLEEmb hpal
    exact ⟨SimpleGraph.Coloring.mk (fun w => embed (c w)) (fun edge =>
      fun equal => c.valid edge (embed.injective equal))⟩
  obtain ⟨colors⟩ := exists_typeTagged_coloring P K good (fun w hw => perType ⟨w,hw⟩)
  let : Nonempty (Fin M) := ⟨⟨0,Mpos⟩⟩
  have budget := blockChromaticEntropy_le_of_retained_coloring P K good colors
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one] at budget
  have logM : Real.log (M:ℝ) ≤ Real.log 2 + score + Real.log ((n:ℝ)+1) +
      Real.log (1+Real.log m) := by
    have Mle : (M:ℝ) ≤ 2*target := by linarith [Nat.ceil_lt_add_one target0]
    have Tpos : 0 < target := zero_lt_one.trans_le target1
    have growth : 1+(n:ℝ)*Real.log m ≤ ((n:ℝ)+1)*(1+Real.log m) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      Real.log (M:ℝ) ≤ Real.log (2*target) := Real.log_le_log (by exact_mod_cast Mpos) Mle
      _ = Real.log 2 + score + Real.log (1+(n:ℝ)*Real.log m) := by
        rw [Real.log_mul (by norm_num) Tpos.ne']
        unfold target
        rw [Real.log_mul (Real.exp_pos _).ne' (by positivity : (1+(n:ℝ)*Real.log m) ≠ 0),
          Real.log_exp, add_assoc]
      _ ≤ _ := by
        have h := Real.log_le_log (by positivity) growth
        rw [Real.log_mul (by positivity : ((n:ℝ)+1) ≠ 0)
          (by positivity : (1+Real.log m) ≠ 0)] at h
        linarith
  have hfirst : 0 < ((n:ℝ)+1)^m := by positivity
  rw [Real.log_mul hfirst.ne' (by exact_mod_cast Mpos.ne'), Real.log_pow] at budget
  dsimp [score, A, m, good] at logM budget ⊢
  linarith

end SublogLookahead.Systems.Logging
