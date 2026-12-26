module

public import SublogLookahead.Systems.Logging.BlockTypePadding

@[expose] public section

/-! Extract large within-type packings from supported typical packing capacity. -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Filter Finset
open InformationTheory.GraphEntropy

/-- Each positive rate below typical packing capacity is witnessed by supported
typical independent sets at arbitrarily large lengths, at every fixed tolerance. -/
theorem exists_indepPacking_above_rate {X : Type*} [Fintype X] [MeasurableSpace X]
    (P : Measure X) (G : (n : ℕ) → SimpleGraph (Fin n → X)) {R τ : ℝ}
    (hR : 0 < R) (below : R < typicalPackingCapacity P G) (hτ : 0 < τ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ ∃ S : Finset (Fin n → X),
      (S : Set _) ⊆ supportedEmpiricalPackingTypical P n τ ∧ (G n).IsIndepSet (S : Set _) ∧
      (n : ℝ)*R < Real.log S.card := by
  classical
  let bounds := {C : ℝ | ∃ τ : ℝ, 0 < τ ∧
    ∀ᶠ n : ℕ in atTop, Real.log (typicalPackingSize P (G n) τ) ≤ (n : ℝ)*C}
  have size_pos (n : ℕ) (δ : ℝ) : 0 < typicalPackingSize P (G n) δ :=
    zero_lt_one.trans_le (le_max_left _ _)
  have bdd : BddBelow bounds := by
    refine ⟨0, ?_⟩
    rintro C ⟨δ,_,size⟩
    obtain ⟨n,bound,hn⟩ := (size.and (eventually_gt_atTop (0 : ℕ))).exists
    have lb : 0 ≤ Real.log (typicalPackingSize P (G n) δ) :=
      Real.log_nonneg (by exact_mod_cast size_pos n δ)
    exact nonneg_of_mul_nonneg_right (lb.trans bound) (by exact_mod_cast hn)
  have often : ∃ᶠ n : ℕ in atTop, (n:ℝ)*R < Real.log (typicalPackingSize P (G n) τ) := by
    by_contra! bound
    exact (not_le_of_gt below) (csInf_le bdd (show R ∈ bounds from ⟨τ,hτ,bound⟩))
  obtain ⟨n,hn,big⟩ := frequently_atTop.1 often (max N 1)
  have hn0 : 0 < n := zero_lt_one.trans_le ((le_max_right N 1).trans hn)
  let T := supportedEmpiricalPackingTypical P n τ
  have gt1 : 1 < typicalPackingSize P (G n) τ := by
    by_contra! small
    have nonpos : Real.log (typicalPackingSize P (G n) τ) ≤ 0 :=
      Real.log_nonpos (by positivity) (by exact_mod_cast small)
    have positive : 0 < (n:ℝ)*R := mul_pos (by exact_mod_cast hn0) hR
    linarith
  have eq : typicalPackingSize P (G n) τ = ((G n).induce T).indepNum := by
    change 1 < max 1 ((G n).induce T).indepNum at gt1
    change max 1 ((G n).induce T).indepNum = ((G n).induce T).indepNum
    exact max_eq_right (by omega)
  obtain ⟨S,hS⟩ := ((G n).induce T).exists_isNIndepSet_indepNum
  let lift : T ↪ (Fin n → X) := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨n,(le_max_left N 1).trans hn,hn0,S.map lift,?_,?_,?_⟩
  · intro w hw
    obtain ⟨u,_,rfl⟩ := mem_map.1 hw
    exact u.2
  · intro u hu v hv neq edge
    obtain ⟨a,ha,rfl⟩ := mem_map.1 hu
    obtain ⟨b,hb,rfl⟩ := mem_map.1 hv
    exact hS.isIndepSet ha hb (fun h => neq (congrArg lift h)) edge
  · rwa [card_map, hS.card_eq, ← eq]

/-- An arbitrarily long typical packing yields a single supported exact type
whose log packing size loses at most the logarithm of the number of count vectors. -/
theorem exists_supported_typePacking_above_rate {X Y : Type*} [Fintype X] [MeasurableSpace X]
    (P : Measure X) (K : X → Y → ℝ) {R τ : ℝ} (hR : 0 < R)
    (below : R < typicalPackingCapacity P (finiteChannelBlockConfusability P K)) (hτ : 0 < τ)
    (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ ∃ (reference : Fin n → X) (S : Finset (Fin n → X)),
      reference ∈ supportedEmpiricalPackingTypical P n τ ∧ reference ∈ S ∧
      (∀ w ∈ S, ∀ a, blockSymbolCount w a = blockSymbolCount reference a) ∧
      (finiteChannelBlockConfusability P K n).IsIndepSet (S : Set _) ∧
      (n:ℝ)*R < Real.log S.card + (Fintype.card X : ℝ)*Real.log (n+1) := by
  obtain ⟨n,hn,hn0,S,supported,independent,big⟩ :=
    exists_indepPacking_above_rate P (finiteChannelBlockConfusability P K) hR below hτ N
  have mass_pos : S.Nonempty := by
    by_contra! empty
    rw [empty, card_empty, Nat.cast_zero, Real.log_zero] at big
    exact (not_lt_of_ge (mul_nonneg (Nat.cast_nonneg _) hR.le)) big
  obtain ⟨reference,T,hr,sub,card,counts⟩ := exists_same_type_subpacking S mass_pos
  refine ⟨n,hn,hn0,reference,T,supported (sub hr),hr,counts,?_,?_⟩
  · exact independent.mono (fun w hw => sub hw)
  · have comparison : (S.card : ℝ) ≤ (T.card : ℝ)*((n:ℝ)+1)^Fintype.card X := by exact_mod_cast card
    have left : 0 < (S.card : ℝ) := by exact_mod_cast mass_pos.card_pos
    have mid : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨reference,hr⟩
    have right : 0 < ((n:ℝ)+1)^Fintype.card X := by positivity
    apply big.trans_le
    simpa only [Real.log_mul mid.ne' right.ne', Real.log_pow] using Real.log_le_log left comparison

/-- With enough suffix space, a seed packing from one supported typical type
can be padded to any other supported typical type. The size is the seed size
raised to the number of complete seed blocks. -/
theorem exists_typePacking_of_nearby_type {X Y : Type*} [Fintype X] [MeasurableSpace X]
    (P : Measure X) (K : X → Y → ℝ) {b k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {γ η τ : ℝ} (minMass : ∀ a, 0 < P.real {a} → γ ≤ P.real {a})
    (hη : 0 ≤ η) (hτ : 0 ≤ τ) (slack : 2*τ ≤ η*γ)
    (fits : (b:ℝ)*(k:ℝ) ≤ (1-η)*(n:ℝ))
    (seed : Fin k → X) (seedTypical : seed ∈ supportedEmpiricalPackingTypical P k τ)
    (target : Fin n → X) (targetTypical : target ∈ supportedEmpiricalPackingTypical P n τ)
    (S : Finset (Fin k → X)) (counts : ∀ w ∈ S, ∀ a, blockSymbolCount w a = blockSymbolCount seed a)
    (independent : (finiteChannelBlockConfusability P K k).IsIndepSet (S : Set _)) :
    ∃ T : Finset (Fin n → X), T.card = S.card^b ∧
      (∀ w ∈ T, ∀ a, blockSymbolCount w a = blockSymbolCount target a) ∧
      (finiteChannelBlockConfusability P K n).IsIndepSet (T : Set _) := by
  classical
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have room (a : X) : b*blockSymbolCount seed a ≤ blockSymbolCount target a := by
    by_cases hp : 0 < P.real {a}
    · have sourceUp := (abs_le.mp ((mem_empiricalPackingTypical_iff_blockSymbolCount P seed τ).1
        seedTypical.1 a)).2
      have targetDown := (abs_le.mp ((mem_empiricalPackingTypical_iff_blockSymbolCount P target τ).1
        targetTypical.1 a)).1
      have pref : (blockSymbolCount seed a : ℝ) ≤ (k:ℝ)*(P.real {a}+τ) := by
        rw [mul_comm]
        exact (div_le_iff₀ hkR).1 (by linarith)
      have suf : (n:ℝ)*(P.real {a}-τ) ≤ (blockSymbolCount target a : ℝ) := by
        rw [mul_comm]
        exact (le_div_iff₀ hnR).1 (by linarith)
      have compare : (1-η)*(P.real {a}+τ) ≤ P.real {a}-τ := by
        nlinarith [mul_le_mul_of_nonneg_left (minMass a hp) hη, mul_nonneg hη hτ]
      have h : (b:ℝ)*(blockSymbolCount seed a : ℝ) ≤ (blockSymbolCount target a : ℝ) := by
        calc
          _ ≤ (b:ℝ)*((k:ℝ)*(P.real {a}+τ)) := mul_le_mul_of_nonneg_left pref (by positivity)
          _ = ((b:ℝ)*(k:ℝ))*(P.real {a}+τ) := by ring
          _ ≤ ((1-η)*(n:ℝ))*(P.real {a}+τ) := mul_le_mul_of_nonneg_right fits (by positivity)
          _ = (n:ℝ)*((1-η)*(P.real {a}+τ)) := by ring
          _ ≤ (n:ℝ)*(P.real {a}-τ) := mul_le_mul_of_nonneg_left compare hnR.le
          _ ≤ _ := suf
      exact_mod_cast h
    · have absent (i : Fin k) : seed i ≠ a := fun eq => hp (eq ▸ seedTypical.2 i)
      rw [blockSymbolCount_eq_sum]
      simp [absent]
  have length : b*k ≤ n := by
    have le : (1-η)*(n:ℝ) ≤ (n:ℝ) := by nlinarith
    exact_mod_cast fits.trans le
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le length
  exact exists_blockPacking_of_type_padding P K S independent _ _ (sum_blockSymbolCount seed)
    counts (sum_blockSymbolCount target) room

end SublogLookahead.Systems.Logging
