module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-! # Lossless source coding with sublogarithmic lookahead

An encoder compresses an i.i.d. finite-alphabet source word `x : Fin n → X` into one fixed-length
message `enc x : M`. A decoder outputs each symbol `x i` from the message together with the
correlated side-information prefix `(y j)_{j ≤ i + d_n}`, where `Y_j | X_j = x` follows a
memoryless row-stochastic channel `K x`. These seven statements establish:

1. A uniform strong converse at every block length `n` and delay `d` with exponent
   `-c n β^(d+1) / (d+1)`, where `c > 0` depends only on the support size bound `N` and rate gap.
2. Complementary graph entropy `complementaryGraphEntropy p K` lower-bounds every fixed-delay
   infimum rate `fixedLookaheadRate p K d`.
3. For every sublogarithmic schedule `d_n = o(log n)`, rates strictly below complementary graph
   entropy force whole-word success at most `exp(-n^(1-ε))` eventually for every `ε > 0`.
4. For every diverging sublogarithmic schedule (`d_n → ∞` and `d_n = o(log n)`), the exact
   infimum reliable rate equals `complementaryGraphEntropy p K`.
5. Strict savings below source entropy under sublogarithmic lookahead are possible iff the
   supported confusability graph is incomplete; when complete, success tends to `0` below `H(X)`.
6. Any schedule eventually `≥ d₀` returning to `d₀` infinitely often has rate equal to
   `fixedLookaheadRate p K d₀`.
7. On the uniform five-cycle edge channel, lookahead `0` requires rate at least `log₂(5/2)`,
   lookahead `1` achieves `log₂(5)/2`, and the two bounds are strictly separated. -/

@[expose] public section

noncomputable section

namespace SublogLookahead.Main

open Filter Finset
open scoped Topology Classical

universe u v w

/-! ## Finite probability distributions, channels, and entropies -/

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

/-! ## Block codes, lookahead decoders, and operational rates -/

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

/-! ## Strong-power confusability graph and complementary graph entropy -/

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

/-! ## Pentagon channel example -/

/-- Uniform distribution on the five vertices of the pentagon `ZMod 5`. -/
def pentagonSource : ZMod 5 → ℝ :=
  fun _ => 1 / 5

/-- Pentagon edge channel: vertex `x` emits one of its two incident edges `x` or `x - 1`
uniformly at random. -/
def pentagonChannel (x y : ZMod 5) : ℝ :=
  if x = y ∨ x = y + 1 then 1 / 2 else 0

/-! ## Principal theorems -/

/-- Uniform strong converse (Theorem 1): for any support size bound `N` and positive rate gap
`gap` (in nats), one universal constant `c > 0` bounds whole-word success by
`2 exp(-c n β^(d+1) / (d+1))` across all lengths `n`, lookaheads `d`, sources with support
`≤ N`, channels, and codes below `fixedLookaheadRate` by `gap`. -/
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
  sorry

/-- Complementary graph entropy lower-bounds every fixed-lookahead reliable rate (Theorem 2). -/
theorem complementary_entropy_le_fixed_lookahead_rate :
    ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
      {p : X → ℝ}, IsProbVec p → ∀ {K : X → Y → ℝ}, IsRowStochastic K →
      ∀ d : ℕ, complementaryGraphEntropy p K ≤ fixedLookaheadRate p K d := by
  sorry

/-- Nearly exponential strong converse on every sublogarithmic schedule (Theorem 2(a)): below
complementary graph entropy (in nats), whole-word success is eventually at most `exp(-n^(1-ε))`
for every `ε > 0`. -/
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
  sorry

/-- Exact reliable rate for every diverging sublogarithmic schedule (Theorem 2(b)): if `d_n → ∞`
and `d_n = o(log n)`, then `scheduledRate p K d = complementaryGraphEntropy p K`. -/
theorem diverging_sublogarithmic_rate :
    ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
      {p : X → ℝ}, IsProbVec p → ∀ {K : X → Y → ℝ}, IsRowStochastic K →
      ∀ (d : ℕ → ℕ), Tendsto d atTop atTop →
        Tendsto (fun n : ℕ => (d n : ℝ) / Real.log n) atTop (𝓝 0) →
        scheduledRate p K d = complementaryGraphEntropy p K := by
  sorry

/-- Criterion for a strict saving below source entropy (Corollary 3): under any sublogarithmic
schedule, reliable coding strictly below `H(X)` is possible iff the supported confusability graph
is incomplete; when complete, whole-word success tends to `0` at every rate strictly below `H(X)`. -/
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
  sorry

/-- Recurring waits (Corollary 8): any schedule eventually `≥ d₀` that returns to
`d₀` infinitely often has reliable rate equal to `fixedLookaheadRate p K d₀`. -/
theorem recurrent_lookahead_rate :
    ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
      {p : X → ℝ}, IsProbVec p → ∀ {K : X → Y → ℝ}, IsRowStochastic K →
      ∀ (d : ℕ → ℕ) (d₀ : ℕ),
        (∀ᶠ n in atTop, d₀ ≤ d n) → (∃ᶠ n in atTop, d n = d₀) →
        scheduledRate p K d = fixedLookaheadRate p K d₀ := by
  sorry

/-- Two waits on the five-cycle (Proposition 9): on the uniform five-cycle edge channel,
lookahead `0` requires rate at least `log₂(5/2)`, lookahead `1` achieves `log₂(5)/2`, and the
two are strictly separated. (The two underlying five-cycle graph entropies are classical.) -/
theorem pentagon_lookahead_separation :
    Real.logb 2 (5 / 2) ≤ fixedLookaheadRate pentagonSource pentagonChannel 0 ∧
    fixedLookaheadRate pentagonSource pentagonChannel 1 ≤ Real.logb 2 5 / 2 ∧
    Real.logb 2 5 / 2 < Real.logb 2 (5 / 2) := by
  sorry

end SublogLookahead.Main
