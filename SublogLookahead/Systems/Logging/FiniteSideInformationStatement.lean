module

public import SublogLookahead.Foundations.Divergence.Entropy
public import SublogLookahead.Foundations.Probability.Kernel
public import SublogLookahead.Foundations.Sequence.NoiseTape
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section

/-! The finite-alphabet iid block recovery model with a side-information deadline. -/

namespace SublogLookahead.Systems.Logging

open SublogLookahead.Foundations.Divergence (entropyBits)
open SublogLookahead.Foundations.Probability (IsRowStochastic)
open SublogLookahead.Foundations.Sequence (tapeLaw)
open MeasureTheory Filter
open scoped ProbabilityTheory Topology Classical

/-- At coordinate `i`, the decoder receives the complete source message and the
side-information word restricted to coordinates through its deadline `i + d`. -/
abbrev FiniteSideInformationDecoder (n d : ℕ) (M X Y : Type*) :=
  M → (i : Fin n) → ((j : Fin n) → j.val ≤ i.val + d → Y) → X

/-- Exact sequence recovery under independent copies of the source and its
conditional channel. The encoder is a function of the complete source word. -/
noncomputable def finiteSideInformationBlockSuccess {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (P : Measure X) {K : X → Y → ℝ} (hK : IsRowStochastic K)
    {n d : ℕ} {M : Type*} (enc : (Fin n → X) → M) (dec : FiniteSideInformationDecoder n d M X Y) : ℝ :=
  (tapeLaw (P ⊗ₘ hK.toKernel) n).real
    {w | ∀ i, dec (enc (fun j => (w j).1)) i (fun j _ => (w j).2) = (w i).1}

/-- The conditional product kernel of a memoryless side channel on a source word. -/
noncomputable def sourceWordChannelKernel {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (n : ℕ) {K : X → Y → ℝ} (hK : IsRowStochastic K) :
    ProbabilityTheory.Kernel (Fin n → X) (Fin n → Y) :=
  ProbabilityTheory.Kernel.ofFunOfCountable
    (fun s : Fin n → X => Measure.pi (fun i : Fin n => hK.toKernel (s i)))

instance {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] (n : ℕ) {K : X → Y → ℝ} (hK : IsRowStochastic K) :
    ProbabilityTheory.IsMarkovKernel (sourceWordChannelKernel n hK) :=
  ⟨fun s => (inferInstance : IsProbabilityMeasure (Measure.pi (fun i : Fin n => hK.toKernel (s i))))⟩

/-- The joint law from any source-word law and its conditional side channel. -/
noncomputable abbrev sourceWordChannelLaw {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    {n : ℕ} (S : Measure (Fin n → X)) {K : X → Y → ℝ} (hK : IsRowStochastic K) :
    Measure ((Fin n → X) × (Fin n → Y)) :=
  S ⊗ₘ sourceWordChannelKernel n hK

/-- Whole-word recovery with one complete message from the source encoder and
only the side-information prefix available at each position's deadline. -/
noncomputable def sourceWordSideInformationSuccess {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    {n d : ℕ} {M : Type*} (S : Measure (Fin n → X)) {K : X → Y → ℝ} (hK : IsRowStochastic K)
    (enc : (Fin n → X) → M) (dec : FiniteSideInformationDecoder n d M X Y) : ℝ :=
  (sourceWordChannelLaw S hK).real
    {w | ∀ i, dec (enc w.1) i (fun j _ => w.2 j) = w.1 i}


universe u v w

/-- With some common positive output on the source support, sublogarithmic
lookahead makes exact block recovery fail below the source entropy. This is
the order-of-growth part of the near-lossless question in Weissman and El Gamal,
*Source Coding with Limited Side Information Lookahead at the Decoder*, §VII. -/
def FiniteSideInformationSublogarithmicConverse : Prop :=
  ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure X) [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K),
    (∃ y, ∀ x, 0 < P.real {x} → 0 < K x y) →
    ∀ (d : ℕ → ℕ), Tendsto (fun n : ℕ => (d n : ℝ) / Real.log n) atTop (𝓝 0) →
    ∀ (M : ℕ → Type w) [∀ n, Fintype (M n)]
      (enc : ∀ n, (Fin n → X) → M n) (dec : ∀ n, FiniteSideInformationDecoder n (d n) (M n) X Y)
      (r : ℝ), r < entropyBits (fun x => P.real {x}) →
      (∀ᶠ n : ℕ in atTop, (Fintype.card (M n) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r)) →
      Tendsto (fun n => finiteSideInformationBlockSuccess P hK (enc n) (dec n)) atTop (𝓝 0)


/-- Reliable fixed-length source-only messages achieve the given rate and
limiting logarithmic side-information lookahead coefficient. -/
def SourceWordLookaheadAchievableAt {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (S : (n : ℕ) → Measure (Fin n → X)) {K : X → Y → ℝ} (hK : IsRowStochastic K)
    (R c : ℝ) : Prop :=
  ∃ d : ℕ → ℕ, (∀ n, (d n : ℝ) ≤ c * Real.log ((n : ℝ) + 1) + 2) ∧
    Tendsto (fun n => (d n : ℝ) / Real.log n) atTop (𝓝 c) ∧
    ∃ M : ℕ → Type u, ∃ _ : ∀ n, Fintype (M n),
      ∃ enc : ∀ n, (Fin n → X) → M n,
      ∃ dec : ∀ n, FiniteSideInformationDecoder n (d n) (M n) X Y,
        Tendsto (fun n => sourceWordSideInformationSuccess (S n) hK (enc n) (dec n)) atTop (𝓝 1) ∧
        (∀ ε > 0, ∀ᶠ n : ℕ in atTop, Real.logb 2 (Fintype.card (M n)) / n ≤ R + ε)


/-- A finite probability law gives positive mass to some source atom. -/
theorem finite_source_support_nonempty {X : Type*} [Fintype X] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] : Nonempty {x : X // 0 < P.real {x}} := by
  by_cases h : ∃ x, 0 < P.real {x}
  · obtain ⟨x, hx⟩ := h
    exact ⟨⟨x, hx⟩⟩
  · have zero (x : X) : P {x} = 0 := by
      apply (measureReal_eq_zero_iff (measure_ne_top P {x})).1
      exact le_antisymm (le_of_not_gt (fun hx => h ⟨x, hx⟩)) measureReal_nonneg
    have emptyMass := measure_iUnion_null zero
    have cover : (⋃ x : X, ({x} : Set X)) = Set.univ := by ext x; simp
    rw [cover, measure_univ] at emptyMass
    exact (one_ne_zero emptyMass).elim


/-- A supported nonconfusable pair allows reliable zero-lookahead decoding
at a fixed binary rate strictly below the source entropy. -/
def FiniteSideInformationNonconfusableAchievability : Prop :=
  ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure X) [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K)
    {a b : X}, a ≠ b → 0 < P.real {a} → 0 < P.real {b} →
    (∀ y, 0 < K a y → ¬ 0 < K b y) →
    ∃ r : ℝ, 0 ≤ r ∧ r < entropyBits (fun x => P.real {x}) ∧
      ∃ enc : ∀ n : ℕ, (Fin n → X) → Fin (2 ^ ⌈(n : ℝ) * r⌉₊),
      ∃ dec : ∀ n : ℕ, FiniteSideInformationDecoder n 0 (Fin (2 ^ ⌈(n : ℝ) * r⌉₊)) X Y,
        Tendsto (fun n => finiteSideInformationBlockSuccess P hK (enc n) (dec n)) atTop (𝓝 1)

/-- Every pair of positive-mass source inputs has a common possible side output. -/
def PairwiseConfusableOnSupport {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) (K : X → Y → ℝ) : Prop :=
  ∀ a b, 0 < P.real {a} → 0 < P.real {b} → ∃ y, 0 < K a y ∧ 0 < K b y

/-- Complete confusability on the source support forces block success to tend
to zero below source entropy when side-information lookahead is sublogarithmic. -/
def FiniteSideInformationPairwiseSublogarithmicConverse : Prop :=
  ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure X) [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K),
    PairwiseConfusableOnSupport P K →
    ∀ (d : ℕ → ℕ), Tendsto (fun n : ℕ => (d n : ℝ) / Real.log n) atTop (𝓝 0) →
    ∀ (M : ℕ → Type w) [∀ n, Fintype (M n)]
      (enc : ∀ n, (Fin n → X) → M n) (dec : ∀ n, FiniteSideInformationDecoder n (d n) (M n) X Y)
      (r : ℝ), r < entropyBits (fun x => P.real {x}) →
      (∀ᶠ n : ℕ in atTop, (Fintype.card (M n) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r)) →
      Tendsto (fun n => finiteSideInformationBlockSuccess P hK (enc n) (dec n)) atTop (𝓝 0)

/-- A channel permits reliable sublogarithmic-lookahead compression strictly
below source entropy exactly when its supported confusability graph is incomplete. -/
def FiniteSideInformationPairwiseSublogarithmicCriterion : Prop :=
  ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure X) [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K)
    (d : ℕ → ℕ), Tendsto (fun n : ℕ => (d n : ℝ) / Real.log n) atTop (𝓝 0) →
    (¬ PairwiseConfusableOnSupport P K ↔
      ∃ r : ℝ, 0 ≤ r ∧ r < entropyBits (fun x => P.real {x}) ∧
        ∃ enc : ∀ n : ℕ, (Fin n → X) → Fin (2 ^ ⌈(n : ℝ) * r⌉₊),
        ∃ dec : ∀ n : ℕ, FiniteSideInformationDecoder n (d n) (Fin (2 ^ ⌈(n : ℝ) * r⌉₊)) X Y,
          Tendsto (fun n => finiteSideInformationBlockSuccess P hK (enc n) (dec n)) atTop (𝓝 1))

/-- The confusability graph of a finite source block. Words outside the positive
source support are isolated. Distinct supported words are adjacent exactly when
they can produce a common side word. -/
def finiteChannelBlockConfusability {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) (K : X → Y → ℝ) (k : ℕ) : SimpleGraph (Fin k → X) where
  Adj a b := a ≠ b ∧ (∀ i, 0 < P.real {a i}) ∧ (∀ i, 0 < P.real {b i}) ∧
    (∀ i, ∃ y, 0 < K (a i) y ∧ 0 < K (b i) y)
  symm := ⟨fun _ _ ⟨h, ha, hb, hy⟩ => ⟨h.symm, hb, ha, fun i =>
    let ⟨y, h₁, h₂⟩ := hy i
    ⟨y, h₂, h₁⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A fixed-length color message for the full chunks, and the uncoded source tail. -/
abbrev ChunkColorMessage (X : Type*) (n k : ℕ) (r : ℝ) :=
  Fin (2 ^ ⌈((n / k : ℕ) : ℝ) * r⌉₊) × (Fin (n % k) → X)

/-- Every rate strictly above the entropy per source symbol of a fixed proper
block coloring is achievable with lookahead one less than the block length. -/
def FiniteChunkColorAchievability : Prop :=
  ∀ {X : Type u} {Y : Type v} {C : Type w} [Fintype X] [Fintype Y] [Fintype C]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    (P : Measure X) [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K)
    {k : ℕ}, 0 < k →
    ∀ (color : (finiteChannelBlockConfusability P K k).Coloring C) {R : ℝ},
    entropyBits (fun c => ((tapeLaw P k).map (fun w => color w)).real {c}) / k < R →
    ∃ r : ℝ, ∃ enc : ∀ n : ℕ, (Fin n → X) → ChunkColorMessage X n k r,
      ∃ dec : ∀ n : ℕ, FiniteSideInformationDecoder n (k-1) (ChunkColorMessage X n k r) X Y,
        (∀ᶠ n : ℕ in atTop, (Fintype.card (ChunkColorMessage X n k r) : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) * R)) ∧
        Tendsto (fun n => finiteSideInformationBlockSuccess P hK (enc n) (dec n)) atTop (𝓝 1)

/-- A lower bound on the rate of a reliable code with fixed side-information lookahead. -/
def FiniteSideInformationFixedLookaheadRateLowerBound
    {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (P : Measure X) {K : X → Y → ℝ} (hK : IsRowStochastic K) (d : ℕ) (lower : ℝ) : Prop :=
  ∀ (M : ℕ → Type w) [∀ n, Fintype (M n)]
    (enc : ∀ n, (Fin n → X) → M n) (dec : ∀ n, FiniteSideInformationDecoder n d (M n) X Y)
    (R : ℝ),
    (∀ᶠ n : ℕ in atTop, (Fintype.card (M n) : ℝ) ≤ (2 : ℝ)^((n : ℝ)*R)) →
    Tendsto (fun n => finiteSideInformationBlockSuccess P hK (enc n) (dec n)) atTop (𝓝 1) →
    lower ≤ R

/-- There are reliable length-indexed codes at the stated fixed lookahead and rate. -/
def FiniteSideInformationFixedLookaheadRateAchievable
    {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (P : Measure X) {K : X → Y → ℝ} (hK : IsRowStochastic K) (d : ℕ) (R : ℝ) : Prop :=
  ∃ size : ℕ → ℕ, ∃ enc : ∀ n, (Fin n → X) → Fin (size n),
    ∃ dec : ∀ n, FiniteSideInformationDecoder n d (Fin (size n)) X Y,
      (∀ᶠ n : ℕ in atTop, (size n : ℝ) ≤ (2 : ℝ)^((n : ℝ)*R)) ∧
      Tendsto (fun n => finiteSideInformationBlockSuccess P hK (enc n) (dec n)) atTop (𝓝 1)

/-- The infimum fixed-length rate for vanishing block error at the given lookahead. -/
noncomputable def finiteSideInformationFixedLookaheadRate
    {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (P : Measure X) {K : X → Y → ℝ} (hK : IsRowStochastic K) (d : ℕ) : ℝ :=
  sInf {R | FiniteSideInformationFixedLookaheadRateAchievable P hK d R}

/-- A sequence of finite-block rates characterizes the reliable fixed-lookahead
rate when it converges to the operational infimum. -/
def FiniteSideInformationFixedLookaheadRateCharacterization
    {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (P : Measure X) {K : X → Y → ℝ} (hK : IsRowStochastic K) (d : ℕ)
    (blockRate : ℕ → ℝ) : Prop :=
  Tendsto blockRate atTop (𝓝 (finiteSideInformationFixedLookaheadRate P hK d))

/-- A covering-template index, the last d source symbols of each complete chunk,
and the remaining source tail. -/
abbrev DeadlineCoverMessage (X : Type*) (n k d : ℕ) (M : Type*) :=
  M × (Fin (n / k) → Fin d → X) × (Fin (n % k) → X)


end SublogLookahead.Systems.Logging
