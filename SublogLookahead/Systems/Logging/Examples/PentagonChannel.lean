module

public import SublogLookahead.Systems.Logging.ChunkColorAchievability
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

@[expose] public section

/-! A five-color square of the pentagon channel with a one-symbol deadline. -/

namespace SublogLookahead.Systems.Logging.Examples

open MeasureTheory Finset
open Foundations.Probability
open Foundations.Divergence (entropyBits)
open Foundations.Sequence (tapeLaw)
open scoped Topology

/-- The side output \(y\) labels the edge with endpoints \(y\) and \(y+1\).
Each vertex samples one of its two incident edges uniformly. -/
noncomputable def pentagonChannel (x y : ZMod 5) : ℝ :=
  if x = y ∨ x = y+1 then 1/2 else 0

theorem pentagonChannel_stochastic : IsRowStochastic pentagonChannel := by
  intro x
  refine ⟨fun y => ?_, ?_⟩
  · unfold pentagonChannel
    split <;> norm_num
  have hneq : x - 1 ≠ x := by
    intro h
    have h' : (1 : ZMod 5) = 0 := by linear_combination -h
    exact (by decide : (1 : ZMod 5) ≠ 0) h'
  have split (y : ZMod 5) : pentagonChannel x y =
      (if y = x then (1:ℝ)/2 else 0) + (if y = x-1 then 1/2 else 0) := by
    have eq : x = y+1 ↔ y = x-1 := by constructor <;> intro h <;> rw [h] <;> abel
    by_cases ha : y = x
    · subst y
      simp [pentagonChannel, Ne.symm hneq]
    · simp only [pentagonChannel, eq, ha, Ne.symm ha, false_or, ite_false, zero_add]
  simp_rw [split, Finset.sum_add_distrib]
  norm_num

/-- Uniform mass on the five vertices of the pentagon. -/
noncomputable def pentagonSource : Measure (ZMod 5) :=
  toMeasure (fun _ => 1/5) ⟨fun _ => by norm_num, by simp [ZMod.card]⟩

instance : IsProbabilityMeasure pentagonSource := isProbabilityMeasure_toMeasure _

@[simp] theorem pentagonSource_atom (x : ZMod 5) : pentagonSource.real {x} = 1/5 :=
  toMeasure_real_singleton _ x

private theorem pentagon_overlap_small {a b : ZMod 5}
    (h : ∃ y, 0 < pentagonChannel a y ∧ 0 < pentagonChannel b y) :
    a - b = 0 ∨ a - b = 1 ∨ a - b = -1 := by
  obtain ⟨y, ha, hb⟩ := h
  have pos (x : ZMod 5) (h : 0 < pentagonChannel x y) : x = y ∨ x = y+1 := by
    unfold pentagonChannel at h
    by_contra hw
    simp [hw] at h
  rcases pos a ha with rfl | rfl <;> rcases pos b hb with rfl | rfl <;> simp

/-- Common side outputs join exactly equal or cyclically adjacent vertices. -/
theorem pentagonChannel_overlap_iff {a b : ZMod 5} :
    (∃ y, 0 < pentagonChannel a y ∧ 0 < pentagonChannel b y) ↔
      a - b = 0 ∨ a - b = 1 ∨ a - b = -1 := by
  refine ⟨pentagon_overlap_small, ?_⟩
  rintro (he | he | he)
  · have eq := sub_eq_zero.mp he
    subst b
    exact ⟨a, by simp [pentagonChannel]⟩
  · have eq : a = b+1 := by linear_combination he
    exact ⟨b, by simp [pentagonChannel, eq]⟩
  · have eq : b = a+1 := by linear_combination -he
    exact ⟨a, by simp [pentagonChannel, eq]⟩

private theorem pentagon_small_zero : ∀ a b : ZMod 5,
    (a = 0 ∨ a = 1 ∨ a = -1) → (b = 0 ∨ b = 1 ∨ b = -1) →
      a + 2*b = 0 → a = 0 ∧ b = 0 := by decide

/-- The modular coloring of two successive pentagon source symbols. -/
noncomputable def pentagonPairColor :
    (finiteChannelBlockConfusability pentagonSource pentagonChannel 2).Coloring (ZMod 5) :=
  SimpleGraph.Coloring.mk (fun w => w 0 + 2*w 1) fun {w w'} ⟨ne, _, _, overlap⟩ eq => by
    have eq' : (w 0 - w' 0) + 2*(w 1 - w' 1) = 0 := by
      calc
        _ = (w 0 + 2*w 1) - (w' 0 + 2*w' 1) := by ring
        _ = 0 := sub_eq_zero.mpr eq
    have ⟨h₀,h₁⟩ := pentagon_small_zero _ _ (pentagon_overlap_small (overlap 0))
      (pentagon_overlap_small (overlap 1)) eq'
    apply ne
    funext i
    fin_cases i
    · exact sub_eq_zero.mp h₀
    · exact sub_eq_zero.mp h₁

/-- The five color fibers each have five equiprobable words. -/
theorem pentagonPairColor_atom (c : ZMod 5) :
    ((tapeLaw pentagonSource 2).map (fun w => pentagonPairColor w)).real {c} = 1/5 := by
  let word (b : ZMod 5) (i : Fin 2) := if i = 0 then c - 2*b else b
  have second (b : ZMod 5) : word b 1 = b := by simp [word]
  have fibers : (fun w => pentagonPairColor w) ⁻¹' {c} = ⋃ b : ZMod 5, {word b} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
    constructor
    · intro h
      refine ⟨w 1, funext fun i => ?_⟩
      have h' : w 0 + 2*w 1 = c := h
      fin_cases i
      · simpa [word] using eq_sub_of_add_eq h'
      · simp [word]
    · rintro ⟨b,rfl⟩
      change word b 0 + 2*word b 1 = c
      simp [word]
  have disj : Pairwise (fun a b : ZMod 5 => Disjoint ({word a} : Set (Fin 2 → ZMod 5)) {word b}) := by
    intro a b h
    rw [Set.disjoint_singleton_left]
    intro h'
    have eq := congrFun (Set.mem_singleton_iff.mp h') (1 : Fin 2)
    exact h (by simpa only [second] using eq)
  have atom (b : ZMod 5) : (tapeLaw pentagonSource 2).real {word b} = 1/25 := by
    rw [measureReal_def, tapeLaw, Measure.pi_singleton, ENNReal.toReal_prod]
    norm_num [Fin.prod_univ_two, ← measureReal_def]
  rw [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _),
    fibers, measureReal_iUnion_fintype disj (fun _ => measurableSet_singleton _)]
  simp [atom, ZMod.card]
  norm_num

/-- The entropy of the color of a uniform pentagon pair is the logarithm of five bits. -/
theorem pentagonPairColor_entropy :
    entropyBits (fun c => ((tapeLaw pentagonSource 2).map (fun w => pentagonPairColor w)).real {c}) =
      Real.logb 2 5 := by
  simp only [pentagonPairColor_atom, entropyBits, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, Nat.cast_ofNat, one_div, Real.logb_inv]
  ring

/-- The pair-color rate is strictly smaller than the one-letter value log₂(5/2). -/
theorem pentagonPairColor_rate_gap :
    Real.logb 2 5 / 2 < Real.logb 2 (5/2) := by
  have h := Real.logb_lt_logb (b := 2) (by norm_num)
    (by norm_num : (0 : ℝ) < 5) (by norm_num : (5 : ℝ) < (5/2)^2)
  rw [Real.logb_pow] at h
  norm_num at h
  linarith

/-- Every rate above half the logarithm of five is achievable with one future side symbol. -/
theorem pentagon_oneLookahead_achievable {R : ℝ} (hr : Real.logb 2 5 / 2 < R) :
    ∃ r : ℝ, ∃ enc : ∀ n : ℕ, (Fin n → ZMod 5) → ChunkColorMessage (ZMod 5) n 2 r,
      ∃ dec : ∀ n : ℕ, FiniteSideInformationDecoder n 1 (ChunkColorMessage (ZMod 5) n 2 r)
          (ZMod 5) (ZMod 5),
        (∀ᶠ n : ℕ in Filter.atTop, (Fintype.card (ChunkColorMessage (ZMod 5) n 2 r) : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) * R)) ∧
        Filter.Tendsto (fun n => finiteSideInformationBlockSuccess pentagonSource
          pentagonChannel_stochastic (enc n) (dec n)) Filter.atTop (𝓝 1) := by
  apply finiteChunkColorAchievability pentagonSource pentagonChannel_stochastic
    (by norm_num : 0 < (2 : ℕ)) pentagonPairColor
  simpa only [pentagonPairColor_entropy, Nat.cast_ofNat] using hr

end SublogLookahead.Systems.Logging.Examples
