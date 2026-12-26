module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import SublogLookahead.Systems.Logging.DeadlineExponential
public import SublogLookahead.Systems.Logging.Examples.PentagonChannel
public import SublogLookahead.Systems.Logging.Examples.PentagonZeroLookahead
public import SublogLookahead.Systems.Logging.MartonReverse
public import SublogLookahead.Systems.Logging.PairwiseLookahead
public import SublogLookahead.Systems.Logging.RecurrentLookaheadRate
public import SublogLookahead.Systems.Logging.SublogarithmicSuccess

/-! # Solutions: lossless source coding with sublogarithmic lookahead

All definitions match `Challenge.lean` identically. The private bridge equips finite alphabets with
the discrete measurable space and connects the elementary finite-sum definitions in `Challenge.lean`
to the standalone `SublogLookahead.Systems.Logging` measure-theoretic development. -/

@[expose] public section

noncomputable section

namespace SublogLookahead.Main

open Filter Finset
open scoped Topology Classical

universe u v w

/-! ## Shared definitions (matching Challenge.lean) -/

/-- Finite probability vector on `α`. -/
def IsProbVec {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Row-stochastic memoryless side channel `K : X → Y → ℝ`. -/
def IsRowStochastic {X Y : Type*} [Fintype Y] (K : X → Y → ℝ) : Prop :=
  ∀ x, IsProbVec (K x)

/-- Common mass overlap `∑ y, min (p y) (q y)` of two channel rows. -/
def massOverlap {Y : Type*} [Fintype Y] (p q : Y → ℝ) : ℝ :=
  ∑ y, min (p y) (q y)

/-- Shannon entropy in bits (`-∑ i, p i * log₂ (p i)`). -/
def entropyBits {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  -∑ i, p i * Real.logb 2 (p i)

/-- Every two supported source symbols can produce a common side symbol. -/
def PairwiseConfusable {X Y : Type*} (p : X → ℝ) (K : X → Y → ℝ) : Prop :=
  ∀ a b, 0 < p a → 0 < p b → ∃ y, 0 < K a y ∧ 0 < K b y

/-- Decoder producing symbol `i` from the message `M` and side symbols `y j` with `j ≤ i + d`. -/
abbrev LookaheadDecoder (n d : ℕ) (M X Y : Type*) :=
  M → (i : Fin n) → ((j : Fin n) → j.val ≤ i.val + d → Y) → X

/-- Exact whole-word recovery probability under i.i.d. `(X_i, Y_i) ~ p(x) K(x, y)`. -/
def blockSuccess {X Y : Type*} [Fintype X] [Fintype Y] (p : X → ℝ) (K : X → Y → ℝ)
    {n d : ℕ} {M : Type*} (enc : (Fin n → X) → M) (dec : LookaheadDecoder n d M X Y) : ℝ :=
  ∑ x : Fin n → X, ∑ y : Fin n → Y,
    if ∀ i, dec (enc x) i (fun j _ => y j) = x i then ∏ i, p (x i) * K (x i) (y i) else 0

/-- A rate `R` (in bits per source symbol) is achievable under schedule `d : ℕ → ℕ` if finite
messages of size at most `2^(n R)` eventually achieve whole-word recovery probability `→ 1`. -/
def ScheduledRateAchievable {X Y : Type*} [Fintype X] [Fintype Y] (p : X → ℝ) (K : X → Y → ℝ)
    (d : ℕ → ℕ) (R : ℝ) : Prop :=
  ∃ size : ℕ → ℕ, ∃ enc : ∀ n, (Fin n → X) → Fin (size n),
    ∃ dec : ∀ n, LookaheadDecoder n (d n) (Fin (size n)) X Y,
      (∀ᶠ n : ℕ in atTop, (size n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R)) ∧
      Tendsto (fun n => blockSuccess p K (enc n) (dec n)) atTop (𝓝 1)

/-- Infimum reliable rate (in bits per symbol) for schedule `d`. -/
def scheduledRate {X Y : Type*} [Fintype X] [Fintype Y] (p : X → ℝ) (K : X → Y → ℝ)
    (d : ℕ → ℕ) : ℝ :=
  sInf {R | ScheduledRateAchievable p K d R}

/-- Infimum reliable rate (in bits per symbol) for constant lookahead `d`. -/
def fixedLookaheadRate {X Y : Type*} [Fintype X] [Fintype Y] (p : X → ℝ) (K : X → Y → ℝ)
    (d : ℕ) : ℝ :=
  scheduledRate p K (fun _ => d)

/-- `k`-th strong power of the supported confusability graph on `Fin k → X`: words outside the
positive support of `p^⊗k` are isolated, and distinct supported words are adjacent iff every
coordinate pair shares a positive-probability side symbol. -/
def blockConfusability {X Y : Type*} (p : X → ℝ) (K : X → Y → ℝ) (k : ℕ) :
    SimpleGraph (Fin k → X) where
  Adj a b := a ≠ b ∧ (∀ i, 0 < p (a i)) ∧ (∀ i, 0 < p (b i)) ∧
    (∀ i, ∃ y, 0 < K (a i) y ∧ 0 < K (b i) y)
  symm := ⟨fun _ _ ⟨h, ha, hb, hy⟩ => ⟨h.symm, hb, ha, fun i =>
    let ⟨y, h₁, h₂⟩ := hy i
    ⟨y, h₂, h₁⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Induced distribution of a coloring `c : (Fin k → X) → C` under the i.i.d. product law `p^⊗k`. -/
def colorMass {X C : Type*} [Fintype X] (p : X → ℝ) {k : ℕ} (c : (Fin k → X) → C) (a : C) : ℝ :=
  ∑ w : Fin k → X, if c w = a then ∏ i, p (w i) else 0

/-- Minimum proper-coloring entropy (in bits) of the `k`-th block confusability graph. -/
def blockChromaticEntropy {X Y : Type*} [Fintype X] (p : X → ℝ) (K : X → Y → ℝ) (k : ℕ) : ℝ :=
  sInf {h | ∃ c : (blockConfusability p K k).Coloring (Fin k → X),
    h = entropyBits (colorMass p c)}

/-- Complementary graph entropy `inf_{k ≥ 1} H_χ(G^⊠k, p^⊗k) / k` in bits per symbol. -/
def complementaryGraphEntropy {X Y : Type*} [Fintype X] (p : X → ℝ) (K : X → Y → ℝ) : ℝ :=
  sInf ((fun k : ℕ => blockChromaticEntropy p K k / (k : ℝ)) '' Set.Ici 1)

/-- Uniform distribution on the five vertices of the pentagon `ZMod 5`. -/
def pentagonSource : ZMod 5 → ℝ :=
  fun _ => 1 / 5

/-- Pentagon edge channel: vertex `x` emits one of its two incident edges `x` or `x - 1`
uniformly at random. -/
def pentagonChannel (x y : ZMod 5) : ℝ :=
  if x = y ∨ x = y + 1 then 1 / 2 else 0

/-! ## Bridge to SublogLookahead.Systems.Logging -/

section Bridge

set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory
open SublogLookahead.Foundations.Probability (toMeasure toMeasure_real_singleton)
open SublogLookahead.Foundations.Sequence (tapeLaw)
open SublogLookahead.Systems.Logging

private theorem hpLib {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbVec p) :
    SublogLookahead.Foundations.Probability.IsProbVec p := hp

private theorem hKLib {X Y : Type*} [Fintype Y] {K : X → Y → ℝ} (hK : IsRowStochastic K) :
    SublogLookahead.Foundations.Probability.IsRowStochastic K := hK

private theorem measureReal_eq_sum_singletons {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (S : Set α) :
    μ.real S = ∑ a : α, if a ∈ S then μ.real {a} else 0 := by
  have hS : S = ⋃ a ∈ Finset.univ.filter (· ∈ S), ({a} : Set α) := by
    ext x
    simp
  conv_lhs => rw [hS]
  rw [measureReal_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
    (fun a _ => measurableSet_singleton a), Finset.sum_filter]

private theorem compProd_toMeasure_real_singleton {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {p : X → ℝ} (hp : IsProbVec p) {K : X → Y → ℝ}
    (hK : IsRowStochastic K) (x : X) (y : Y) :
    (toMeasure p (hpLib hp) ⊗ₘ (hKLib hK).toKernel).real {(x, y)} = p x * K x y := by
  rw [measureReal_def, ← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton y),
    lintegral_singleton, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    SublogLookahead.Foundations.Probability.IsRowStochastic.toKernel_real_singleton,
    toMeasure_real_singleton, mul_comm]

private theorem blockSuccess_eq_lib {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {p : X → ℝ} (hp : IsProbVec p) {K : X → Y → ℝ}
    (hK : IsRowStochastic K) {n d : ℕ} {M : Type*} (enc : (Fin n → X) → M)
    (dec : LookaheadDecoder n d M X Y) :
    blockSuccess p K enc dec =
      finiteSideInformationBlockSuccess (toMeasure p (hpLib hp)) (hKLib hK) enc dec := by
  unfold finiteSideInformationBlockSuccess blockSuccess
  rw [measureReal_eq_sum_singletons]
  have hterm (w : Fin n → X × Y) :
      (tapeLaw (toMeasure p (hpLib hp) ⊗ₘ (hKLib hK).toKernel) n).real {w} =
        ∏ i, p (w i).1 * K (w i).1 (w i).2 := by
    rw [SublogLookahead.Foundations.Probability.measureReal_tapeLaw_singleton]
    exact Finset.prod_congr rfl fun i _ => compProd_toMeasure_real_singleton hp hK (w i).1 (w i).2
  simp_rw [hterm]
  rw [← Fintype.sum_prod_type']
  let e : ((Fin n → X) × (Fin n → Y)) ≃ (Fin n → X × Y) :=
    ⟨fun xy i => (xy.1 i, xy.2 i), fun w => (fun i => (w i).1, fun i => (w i).2),
     fun _ => rfl, fun _ => rfl⟩
  exact Fintype.sum_equiv e
    (fun xy => if ∀ i, dec (enc xy.1) i (fun j _ => xy.2 j) = xy.1 i then
      ∏ i, p (xy.1 i) * K (xy.1 i) (xy.2 i) else 0)
    (fun w => if ∀ i, dec (enc fun j => (w j).1) i (fun j _ => (w j).2) = (w i).1 then
      ∏ i, p (w i).1 * K (w i).1 (w i).2 else 0)
    (fun _ => rfl)

private theorem scheduledRate_eq_lib {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {p : X → ℝ} (hp : IsProbVec p) {K : X → Y → ℝ}
    (hK : IsRowStochastic K) (d : ℕ → ℕ) :
    scheduledRate p K d =
      finiteSideInformationScheduledRate (toMeasure p (hpLib hp)) (hKLib hK) d := by
  unfold scheduledRate finiteSideInformationScheduledRate
  congr 1
  ext R
  unfold ScheduledRateAchievable FiniteSideInformationScheduledRateAchievable
  simp_rw [blockSuccess_eq_lib hp hK]

private theorem fixedLookaheadRate_eq_lib {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {p : X → ℝ} (hp : IsProbVec p) {K : X → Y → ℝ}
    (hK : IsRowStochastic K) (d : ℕ) :
    fixedLookaheadRate p K d =
      finiteSideInformationFixedLookaheadRate (toMeasure p (hpLib hp)) (hKLib hK) d := by
  unfold fixedLookaheadRate scheduledRate finiteSideInformationFixedLookaheadRate
  congr 1
  ext R
  unfold ScheduledRateAchievable FiniteSideInformationFixedLookaheadRateAchievable
  simp_rw [blockSuccess_eq_lib hp hK]

private theorem blockConfusability_adj_iff {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : X → ℝ} (hp : IsProbVec p) (K : X → Y → ℝ) (k : ℕ)
    {a b : Fin k → X} :
    (blockConfusability p K k).Adj a b ↔
      (finiteChannelBlockConfusability (toMeasure p (hpLib hp)) K k).Adj a b := by
  simp only [blockConfusability, finiteChannelBlockConfusability, toMeasure_real_singleton]

private theorem map_tapeLaw_real_singleton {X C : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace C] [MeasurableSingletonClass C]
    {p : X → ℝ} (hp : IsProbVec p) {k : ℕ} (c : (Fin k → X) → C) (a : C) :
    ((tapeLaw (toMeasure p (hpLib hp)) k).map c).real {a} = colorMass p c a := by
  rw [map_measureReal_apply (measurable_of_finite c) (measurableSet_singleton a),
    measureReal_eq_sum_singletons]
  unfold colorMass
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Set.mem_preimage, Set.mem_singleton_iff,
    SublogLookahead.Foundations.Probability.measureReal_tapeLaw_singleton,
    SublogLookahead.Foundations.Probability.tensor, toMeasure_real_singleton]

private theorem blockChromaticEntropy_eq_lib {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : X → ℝ} (hp : IsProbVec p) (K : X → Y → ℝ) (k : ℕ) :
    blockChromaticEntropy p K k =
      SublogLookahead.Systems.Logging.blockChromaticEntropy (toMeasure p (hpLib hp)) K k := by
  unfold blockChromaticEntropy
  have hset : {h | ∃ c : (blockConfusability p K k).Coloring (Fin k → X),
      h = entropyBits (colorMass p c)} =
      {h | ∃ c : (finiteChannelBlockConfusability (toMeasure p (hpLib hp)) K k).Coloring (Fin k → X),
        h = SublogLookahead.InformationTheory.SourceCoding.bits
          ((tapeLaw (toMeasure p (hpLib hp)) k).map fun w => c w)} := by
    ext h
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨SimpleGraph.Coloring.mk c (fun {u v} huv =>
        c.valid ((blockConfusability_adj_iff hp K k).2 huv)), ?_⟩
      rw [SublogLookahead.InformationTheory.SourceCoding.bits_def]
      unfold entropyBits
      simp_rw [map_tapeLaw_real_singleton hp]
      rfl
    · rintro ⟨c, rfl⟩
      refine ⟨SimpleGraph.Coloring.mk c (fun {u v} huv =>
        c.valid ((blockConfusability_adj_iff hp K k).1 huv)), ?_⟩
      rw [SublogLookahead.InformationTheory.SourceCoding.bits_def]
      unfold entropyBits
      simp_rw [map_tapeLaw_real_singleton hp]
      rfl
  rw [hset]
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · obtain ⟨c, hc⟩ := blockChromaticEntropy_attained (toMeasure p (hpLib hp)) K k
    exact ⟨c, hc.symm⟩
  · rintro _ ⟨c, rfl⟩
    exact blockChromaticEntropy_le_map_bits (toMeasure p (hpLib hp)) K c

private theorem complementaryGraphEntropy_eq_lib {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : X → ℝ} (hp : IsProbVec p) (K : X → Y → ℝ) :
    complementaryGraphEntropy p K = normalizedBlockChromaticEntropy (toMeasure p (hpLib hp)) K := by
  unfold complementaryGraphEntropy normalizedBlockChromaticEntropy
  congr 1
  ext r
  simp_rw [blockChromaticEntropy_eq_lib hp K]

end Bridge

/-! ## Principal theorem proofs -/

section Proofs

set_option linter.style.haveILetI false

/-- Uniform strong converse (Theorem 1). -/
theorem uniform_strong_converse :
    ∀ (N : ℕ) {gap : ℝ}, 0 < gap →
      ∃ c : ℝ, 0 < c ∧
        ∀ {X : Type u} [Fintype X] {p : X → ℝ}, IsProbVec p →
          Nat.card {x : X // 0 < p x} ≤ N →
        ∀ {Y : Type v} [Fintype Y] {K : X → Y → ℝ}, IsRowStochastic K →
        ∀ {β : ℝ}, 0 < β → β ≤ 1 →
          (∀ x x', 0 < p x → 0 < p x' →
            (∃ y, 0 < K x y ∧ 0 < K x' y) → β ≤ massOverlap (K x) (K x')) →
          ∀ {n d : ℕ} {M : Type w} [Fintype M]
            (enc : (Fin n → X) → M) (dec : LookaheadDecoder n d M X Y),
            Real.log (Fintype.card M) ≤
              n * (Real.log 2 * fixedLookaheadRate p K d - gap) →
            blockSuccess p K enc dec ≤
              2 * Real.exp (-c * n * β ^ (d + 1) / (d + 1 : ℝ)) := by
  intro N gap hgap
  obtain ⟨c, hc, hbound⟩ :=
    SublogLookahead.Systems.Logging.finite_side_information_deadline_exponential_converse.{u, v, w}
      N hgap
  refine ⟨c, hc, ?_⟩
  intro X _ p hp hsupp Y _ K hK β hβ hβ1 hover n d M _ enc dec hrate
  letI : MeasurableSpace X := ⊤
  letI : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  letI : MeasurableSpace Y := ⊤
  letI : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  have hsupp' : Nat.card {x : X // 0 < (SublogLookahead.Foundations.Probability.toMeasure p (hpLib hp)).real {x}} ≤ N := by
    simpa only [SublogLookahead.Foundations.Probability.toMeasure_real_singleton] using hsupp
  have hover' : ∀ x x',
      0 < (SublogLookahead.Foundations.Probability.toMeasure p (hpLib hp)).real {x} →
      0 < (SublogLookahead.Foundations.Probability.toMeasure p (hpLib hp)).real {x'} →
      (∃ y, 0 < K x y ∧ 0 < K x' y) →
      β ≤ SublogLookahead.Foundations.Probability.massOverlap (K x) (K x') := by
    simpa only [SublogLookahead.Foundations.Probability.toMeasure_real_singleton,
      massOverlap, SublogLookahead.Foundations.Probability.massOverlap] using hover
  rw [blockSuccess_eq_lib hp hK]
  rw [fixedLookaheadRate_eq_lib hp hK] at hrate
  exact hbound (SublogLookahead.Foundations.Probability.toMeasure p (hpLib hp))
    hsupp' (hKLib hK) hβ hβ1 hover' enc dec hrate

/-- Complementary graph entropy lower-bounds every fixed-lookahead reliable rate (Theorem 2). -/
theorem complementary_entropy_le_fixed_lookahead_rate :
    ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
      {p : X → ℝ}, IsProbVec p → ∀ {K : X → Y → ℝ}, IsRowStochastic K →
      ∀ d : ℕ, complementaryGraphEntropy p K ≤ fixedLookaheadRate p K d := by
  intro X Y _ _ p hp K hK d
  letI : MeasurableSpace X := ⊤
  letI : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  letI : MeasurableSpace Y := ⊤
  letI : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  rw [complementaryGraphEntropy_eq_lib hp K, fixedLookaheadRate_eq_lib hp hK]
  exact SublogLookahead.Systems.Logging.normalizedBlockChromaticEntropy_le_fixedLookaheadRate
    (SublogLookahead.Foundations.Probability.toMeasure p (hpLib hp)) (hKLib hK) d

/-- Nearly exponential strong converse on every sublogarithmic schedule (Theorem 2(a)). -/
theorem sublogarithmic_nearly_exponential_converse :
    ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
      {p : X → ℝ}, IsProbVec p → ∀ {K : X → Y → ℝ}, IsRowStochastic K →
      ∀ (d : ℕ → ℕ), Tendsto (fun n : ℕ => (d n : ℝ) / Real.log n) atTop (𝓝 0) →
      ∀ (M : ℕ → Type w) [∀ n, Fintype (M n)] (enc : ∀ n, (Fin n → X) → M n)
        (dec : ∀ n, LookaheadDecoder n (d n) (M n) X Y) (r : ℝ),
        r < Real.log 2 * complementaryGraphEntropy p K →
        (∀ᶠ n : ℕ in atTop, Real.log (Fintype.card (M n)) ≤ (n : ℝ) * r) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
          blockSuccess p K (enc n) (dec n) ≤ Real.exp (-((n : ℝ) ^ (1 - ε))) := by
  intro X Y _ _ p hp K hK d hd M _ enc dec r hr hbud ε hε
  letI : MeasurableSpace X := ⊤
  letI : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  letI : MeasurableSpace Y := ⊤
  letI : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  have hr' : r < SublogLookahead.Systems.Logging.finiteChannelComplementaryGraphEntropy
      (SublogLookahead.Foundations.Probability.toMeasure p (hpLib hp)) K := by
    rw [complementaryGraphEntropy_eq_lib hp K,
      SublogLookahead.Systems.Logging.normalizedBlockChromaticEntropy_eq_capacity_form
        (SublogLookahead.Foundations.Probability.toMeasure p (hpLib hp)) (hKLib hK)] at hr
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    simpa only [mul_div_cancel₀ _ hlog] using hr
  have h := SublogLookahead.Systems.Logging.finite_side_information_sublogarithmic_success.{u, v, w}
    (SublogLookahead.Foundations.Probability.toMeasure p (hpLib hp)) (hKLib hK) d hd M enc dec r hr' hbud ε hε
  simpa only [blockSuccess_eq_lib hp hK] using h

/-- Exact reliable rate for every diverging sublogarithmic schedule (Theorem 2(b)). -/
theorem diverging_sublogarithmic_rate :
    ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
      {p : X → ℝ}, IsProbVec p → ∀ {K : X → Y → ℝ}, IsRowStochastic K →
      ∀ (d : ℕ → ℕ), Tendsto d atTop atTop →
        Tendsto (fun n : ℕ => (d n : ℝ) / Real.log n) atTop (𝓝 0) →
        scheduledRate p K d = complementaryGraphEntropy p K := by
  intro X Y _ _ p hp K hK d hdiv hsub
  letI : MeasurableSpace X := ⊤
  letI : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  letI : MeasurableSpace Y := ⊤
  letI : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  rw [scheduledRate_eq_lib hp hK, complementaryGraphEntropy_eq_lib hp K,
    SublogLookahead.Systems.Logging.normalizedBlockChromaticEntropy_eq_capacity_form
      (SublogLookahead.Foundations.Probability.toMeasure p (hpLib hp)) (hKLib hK)]
  exact SublogLookahead.Systems.Logging.finite_side_information_diverging_sublogarithmic_rate
    (SublogLookahead.Foundations.Probability.toMeasure p (hpLib hp)) (hKLib hK) d hdiv hsub

/-- Criterion for a strict saving below source entropy (Corollary 3). -/
theorem pairwise_sublogarithmic_criterion :
    ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
      {p : X → ℝ}, IsProbVec p → ∀ {K : X → Y → ℝ}, IsRowStochastic K →
      ∀ (d : ℕ → ℕ), Tendsto (fun n : ℕ => (d n : ℝ) / Real.log n) atTop (𝓝 0) →
      (¬ PairwiseConfusable p K ↔
        ∃ r : ℝ, 0 ≤ r ∧ r < entropyBits p ∧
          ∃ enc : ∀ n : ℕ, (Fin n → X) → Fin (2 ^ ⌈(n : ℝ) * r⌉₊),
          ∃ dec : ∀ n : ℕ, LookaheadDecoder n (d n) (Fin (2 ^ ⌈(n : ℝ) * r⌉₊)) X Y,
            Tendsto (fun n => blockSuccess p K (enc n) (dec n)) atTop (𝓝 1)) ∧
      (PairwiseConfusable p K →
        ∀ (M : ℕ → Type w) [∀ n, Fintype (M n)]
          (enc : ∀ n, (Fin n → X) → M n) (dec : ∀ n, LookaheadDecoder n (d n) (M n) X Y)
          (r : ℝ), r < entropyBits p →
          (∀ᶠ n : ℕ in atTop, (Fintype.card (M n) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r)) →
          Tendsto (fun n => blockSuccess p K (enc n) (dec n)) atTop (𝓝 0)) := by
  intro X Y _ _ p hp K hK d hd
  letI : MeasurableSpace X := ⊤
  letI : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  letI : MeasurableSpace Y := ⊤
  letI : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  have hpc : PairwiseConfusable p K ↔
      SublogLookahead.Systems.Logging.PairwiseConfusableOnSupport
        (SublogLookahead.Foundations.Probability.toMeasure p (hpLib hp)) K := by
    simp only [PairwiseConfusable, SublogLookahead.Systems.Logging.PairwiseConfusableOnSupport,
      SublogLookahead.Foundations.Probability.toMeasure_real_singleton]
  have hent : entropyBits p = SublogLookahead.Foundations.Divergence.entropyBits
      (fun x => (SublogLookahead.Foundations.Probability.toMeasure p (hpLib hp)).real {x}) := by
    simp only [entropyBits, SublogLookahead.Foundations.Divergence.entropyBits,
      SublogLookahead.Foundations.Probability.toMeasure_real_singleton]
  refine ⟨?_, ?_⟩
  · have hcrit :=
      SublogLookahead.Systems.Logging.finiteSideInformationPairwiseSublogarithmicCriterion.{u, v}
        (SublogLookahead.Foundations.Probability.toMeasure p (hpLib hp)) (hKLib hK) d hd
    simp_rw [← hpc, ← hent, blockSuccess_eq_lib hp hK] at hcrit ⊢
    exact hcrit
  · intro hcomp M _ enc dec r hr hcard
    have hconv :=
      SublogLookahead.Systems.Logging.finiteSideInformationPairwiseSublogarithmicConverse.{u, v, w}
        (SublogLookahead.Foundations.Probability.toMeasure p (hpLib hp)) (hKLib hK)
        (hpc.mp hcomp) d hd M enc dec r (hent ▸ hr) hcard
    simpa only [blockSuccess_eq_lib hp hK] using hconv

/-- Recurring waits (Corollary 8). -/
theorem recurrent_lookahead_rate :
    ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
      {p : X → ℝ}, IsProbVec p → ∀ {K : X → Y → ℝ}, IsRowStochastic K →
      ∀ (d : ℕ → ℕ) (d₀ : ℕ),
        (∀ᶠ n in atTop, d₀ ≤ d n) → (∃ᶠ n in atTop, d n = d₀) →
        scheduledRate p K d = fixedLookaheadRate p K d₀ := by
  intro X Y _ _ p hp K hK d d₀ hge hoften
  letI : MeasurableSpace X := ⊤
  letI : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  letI : MeasurableSpace Y := ⊤
  letI : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  rw [scheduledRate_eq_lib hp hK, fixedLookaheadRate_eq_lib hp hK]
  exact SublogLookahead.Systems.Logging.finite_side_information_recurrent_lookahead_rate
    (SublogLookahead.Foundations.Probability.toMeasure p (hpLib hp)) (hKLib hK) d d₀ hge hoften

/-- Two waits on the five-cycle (Proposition 9). -/
theorem pentagon_lookahead_separation :
    Real.logb 2 (5 / 2) ≤ fixedLookaheadRate pentagonSource pentagonChannel 0 ∧
    fixedLookaheadRate pentagonSource pentagonChannel 1 ≤ Real.logb 2 5 / 2 ∧
    Real.logb 2 5 / 2 < Real.logb 2 (5 / 2) := by
  have hp : IsProbVec pentagonSource := ⟨fun _ => by unfold pentagonSource; norm_num, by
    unfold pentagonSource; simp [ZMod.card]⟩
  have hK : IsRowStochastic pentagonChannel :=
    SublogLookahead.Systems.Logging.Examples.pentagonChannel_stochastic
  have hP : SublogLookahead.Foundations.Probability.toMeasure pentagonSource (hpLib hp) =
      SublogLookahead.Systems.Logging.Examples.pentagonSource := rfl
  refine ⟨?_, ?_, SublogLookahead.Systems.Logging.Examples.pentagonPairColor_rate_gap⟩
  · rw [fixedLookaheadRate_eq_lib hp hK, hP]
    refine le_csInf
      (SublogLookahead.Systems.Logging.fixedDeadline_achievable_rates_nonempty
        SublogLookahead.Systems.Logging.Examples.pentagonSource
        SublogLookahead.Systems.Logging.Examples.pentagonChannel_stochastic 0) ?_
    rintro R ⟨size, enc, dec, hbud, hrel⟩
    have hcard : ∀ᶠ n : ℕ in atTop, (Fintype.card (Fin (size n)) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
      simpa only [Fintype.card_fin] using hbud
    exact SublogLookahead.Systems.Logging.Examples.pentagon_zeroLookahead_rate_lower
      (fun n => Fin (size n)) enc dec R hcard hrel
  · rw [fixedLookaheadRate_eq_lib hp hK, hP]
    have hach : ∀ R : ℝ, Real.logb 2 5 / 2 < R →
        SublogLookahead.Systems.Logging.FiniteSideInformationFixedLookaheadRateAchievable
          SublogLookahead.Systems.Logging.Examples.pentagonSource
          SublogLookahead.Systems.Logging.Examples.pentagonChannel_stochastic 1 R := by
      intro R hR
      obtain ⟨r, enc, dec, hbud, hrel⟩ :=
        SublogLookahead.Systems.Logging.Examples.pentagon_oneLookahead_achievable hR
      let e (n : ℕ) := Fintype.equivFin (SublogLookahead.Systems.Logging.ChunkColorMessage (ZMod 5) n 2 r)
      refine ⟨fun n => Fintype.card (SublogLookahead.Systems.Logging.ChunkColorMessage (ZMod 5) n 2 r),
        fun n w => e n (enc n w), fun n m => dec n ((e n).symm m), hbud, ?_⟩
      exact hrel.congr fun n => by
        simp only [SublogLookahead.Systems.Logging.finiteSideInformationBlockSuccess,
          Equiv.symm_apply_apply]
    have hbdd : BddBelow {R | SublogLookahead.Systems.Logging.FiniteSideInformationFixedLookaheadRateAchievable
        SublogLookahead.Systems.Logging.Examples.pentagonSource
        SublogLookahead.Systems.Logging.Examples.pentagonChannel_stochastic 1 R} := by
      refine ⟨0, ?_⟩
      rintro R ⟨size, enc, _, hbud, _⟩
      by_contra! hneg
      have hbase_pos : (0 : ℝ) ≤ (2 : ℝ) ^ R := (Real.rpow_pos_of_pos (by norm_num) R).le
      have hbase_lt : (2 : ℝ) ^ R < 1 := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hneg
      have htend : Tendsto (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) * R)) atTop (𝓝 0) := by
        have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hbase_pos hbase_lt
        refine hpow.congr fun n => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
      obtain ⟨n, hn1, hn2⟩ := (hbud.and (htend.eventually (eventually_lt_nhds zero_lt_one))).exists
      have hpos_nat : 1 ≤ size n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt (enc n (fun _ => 0)).isLt)
      have hpos : (1 : ℝ) ≤ (size n : ℝ) := by exact_mod_cast hpos_nat
      linarith
    refine le_of_forall_pos_le_add fun ε hε => ?_
    exact csInf_le hbdd (hach (Real.logb 2 5 / 2 + ε) (by linarith))

end Proofs

end SublogLookahead.Main
