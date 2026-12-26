module

public import SublogLookahead.Systems.Logging.BlockwisePrefixPredictionCounting
public import SublogLookahead.Systems.Logging.HeavyAtomGeometric
import SublogLookahead.InformationTheory.SourceCoding.SideInfoFixedLength

@[expose] public section

/-! # A finite iid converse for early-block predictions

The entropy gap pays for a mistake mask, the unpredicted suffixes and tail,
and the early words on mistaken blocks.
-/

namespace SublogLookahead.Systems.Logging

open Finset MeasureTheory Filter
open SublogLookahead.Foundations.Execution (Prefix)
open SublogLookahead.Foundations.Divergence (entropyBits)
open SublogLookahead.Foundations.Sequence (tapeLaw)
open SublogLookahead.Foundations.Probability (eventMass_def)
open SublogLookahead.InformationTheory.SourceCoding (mass_atoms_eq)
open scoped Classical Topology

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The few-mistake event is bounded by the mass of iid words heavier than
a given cutoff plus the cutoff times the blockwise description count. -/
theorem blockwise_prefix_prediction_event_bound (P : Measure X) [IsProbabilityMeasure P]
    {n m early late tail : ℕ} {M : Type*} [Fintype M]
    (split : (Fin n → X) ≃ ((Fin m → (Fin early → X) × (Fin late → X)) × (Fin tail → X)))
    (enc : (Fin n → X) → M)
    (predict : M → (i : Fin m) →
      Prefix (fun _ : Fin m => (Fin early → X) × (Fin late → X)) i → (Fin early → X))
    (k : ℕ) {cap : ℝ} (hcap : 0 ≤ cap) :
    (tapeLaw P n).real {s | blockPrefixMistakes predict (enc s) (split s).1 < k} ≤
      (tapeLaw P n).real {s | cap < (tapeLaw P n).real {s}} +
        cap * ((Fintype.card M : ℝ) * 2^m * (Fintype.card X : ℝ)^(m * late + tail + early * k)) := by
  let few (s : Fin n → X) := blockPrefixMistakes predict (enc s) (split s).1 < k
  let grouped := fun u => blockPrefixMistakes predict (enc (split.symm u)) u.1 < k
  obtain ⟨anchor⟩ := nonempty_of_isProbabilityMeasure P
  have count := blockwise_prefix_prediction_small_error_card_le (fun _ : Fin early => anchor)
    (enc ∘ split.symm) predict k
  have transfer : ((univ.filter few).card : ℝ) = ((univ.filter grouped).card : ℝ) := by
    rw [← sum_boole, ← sum_boole]
    exact Fintype.sum_equiv split _ _ fun s => by simp
  have atoms :
      (tapeLaw P n).real {s | few s} ≤ (tapeLaw P n).real {s | cap < (tapeLaw P n).real {s}} +
        cap * ((univ.filter few).card : ℝ) := by
    rw [← mass_atoms_eq, ← mass_atoms_eq, eventMass_def, eventMass_def, ← sum_boole, mul_sum,
      ← sum_add_distrib]
    apply sum_le_sum
    intro s _
    change (if few s then (tapeLaw P n).real {s} else 0) ≤
      (if cap < (tapeLaw P n).real {s} then (tapeLaw P n).real {s} else 0) +
        cap * (if few s then 1 else 0)
    have hw : 0 ≤ (tapeLaw P n).real {s} := measureReal_nonneg
    split_ifs <;> simp_all
  apply atoms.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hcap))
  rw [transfer]
  rw [show m * late + tail + early * k = early * k + (late * m + tail) by ring, pow_add, pow_add,
    pow_mul, pow_mul]
  simpa [mul_assoc] using count

/-- Uniform entropy converse for grouped prefix prediction with explicit
bit costs for the error mask, suffixes, tail and mistaken early words. -/
theorem blockwisePrefixPredictionEntropyBound : BlockwisePrefixPredictionEntropyBound := by
  intro X _ _ _ P _ r hr
  let H := entropyBits fun x => P.real {x}
  let δ := (H - r) / 3
  have hδ : 0 < δ := div_pos (sub_pos.mpr hr) (by norm_num)
  obtain ⟨b, hb, hb₁, heavy⟩ := iid_heavy_atom_geometric_bound P hδ
  let γ := (2 : ℝ)^(r - H + 2 * δ)
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hγ₁ : γ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by dsimp [δ]; linarith)
  refine ⟨δ, hδ, fun n => b^n + γ^n, ?_, ?_⟩
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb₁).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hγ hγ₁)
  · intro n m early late tail M _ split enc pred k rate overhead
    let cap := (2 : ℝ)^(-(n : ℝ) * (H - δ))
    let words := m * late + tail + early * k
    have : Nonempty X := nonempty_of_isProbabilityMeasure P
    have hX : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos (α := X)
    have descriptions : (2 : ℝ)^(m : ℕ) * (Fintype.card X : ℝ)^words ≤ (2 : ℝ)^(δ * n) := by
      have eq : (2 : ℝ)^((m : ℝ) + (words : ℝ) * Real.logb 2 (Fintype.card X)) =
          (2 : ℝ)^(m : ℕ) * (Fintype.card X : ℝ)^words := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast, mul_comm (words : ℝ),
          Real.rpow_mul_natCast (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hX]
      rw [← eq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) overhead
    apply (blockwise_prefix_prediction_event_bound P split enc pred k
      (cap := cap) (by positivity)).trans (add_le_add (heavy n) ?_)
    calc
      _ ≤ cap * ((2:ℝ)^((n:ℝ)*r) * (2:ℝ)^(δ*n)) := by
        rw [mul_assoc (Fintype.card M : ℝ)]
        gcongr
      _ = γ^n := by
        dsimp [cap, γ]
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_mul_natCast (by norm_num)]
        congr 1
        ring

end SublogLookahead.Systems.Logging
