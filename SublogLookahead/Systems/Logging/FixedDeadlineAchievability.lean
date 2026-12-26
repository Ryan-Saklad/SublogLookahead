module

public import SublogLookahead.Systems.Logging.DeadlineChunkCover
public import SublogLookahead.Systems.Logging.ChunkColorAchievability
public import SublogLookahead.InformationTheory.GraphEntropy.PackingAttainment
public import SublogLookahead.InformationTheory.GraphEntropy.PackingCover
public import SublogLookahead.InformationTheory.SourceCoding.ConditionalAEP

@[expose] public section

/-! Reliable fixed-lookahead coding above the finite deadline-block upper bound.

The rate bound is the achievability direction in Weissman and El Gamal,
“Source Coding with Limited-Look-Ahead Side Information at the Decoder” (2006),
Theorem 6. The construction covers the complete chunk tape with independent-set
templates and transmits the coordinates whose deadlines cross a chunk boundary. -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Finset Filter Foundations.Probability
open Foundations.Sequence (tapeLaw)
open Foundations.Decision (mean)
open InformationTheory.GraphEntropy
open InformationTheory.SourceCoding (atom_iid)
open scoped Topology

/-- At a fixed lookahead d, the normalized deadline-block graph entropy plus
the uncoded cost of d late letters per block is an achievable rate threshold. -/
theorem fixedDeadline_graphEntropy_rate_achievable
    {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure X) [IsProbabilityMeasure P] (hP : IsFullSupportMeasure P)
    {K : X → Y → ℝ} (hK : IsRowStochastic K) {k d : ℕ} (hk : 0 < k) (hdk : d ≤ k)
    {R : ℝ}
    (rate : (graphEntropy (deadlineGraph k d K) (tapeLaw P k) +
      (d : ℝ)*Real.logb 2 (Fintype.card X))/(k : ℝ) < R) :
    FiniteSideInformationFixedLookaheadRateAchievable P hK d R := by
  classical
  have : Nonempty X := nonempty_of_isProbabilityMeasure P
  let μ := tapeLaw P k
  have full : IsFullSupportMeasure μ := by
    apply isFullSupportMeasure_iff_real_pos.mpr
    intro v
    change (tapeLaw P k).real {v} > 0
    rw [atom_iid]
    exact Finset.prod_pos fun i _ => isFullSupportMeasure_iff_real_pos.mp hP (v i)
  obtain ⟨a, ha, ap, optimal⟩ := entropy_attained (deadlineGraph k d K) μ full
  let lateCost := (d : ℝ) * Real.logb 2 (Fintype.card X)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have gap : loss μ a + lateCost < (k : ℝ)*R := by
    rw [optimal]
    exact (div_lt_iff₀ hkR).mp rate |>.trans_eq (mul_comm _ _)
  let r := (loss μ a + ((k : ℝ)*R - lateCost))/2
  have above : loss μ a < r := by dsimp [r]; linarith
  have below : r + lateCost < (k : ℝ)*R := by dsimp [r]; linarith
  have loss_nonneg : 0 ≤ loss μ a := by
    unfold loss mean
    apply neg_nonneg.mpr
    exact sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg
      (Real.logb_nonpos (by norm_num) (ap v).le (coordinate_bounds ha v).2)
  obtain ⟨J, S, hS, book, book_lim⟩ := exists_packing_product_covers _ μ ha ap above
  let M (n : ℕ) := DeadlineCoverMessage X n k d
    (Fin (2^⌈((n/k : ℕ):ℝ)*r⌉₊))
  let miss (m : ℕ) : Set (Fin m → Fin k → X) := {u | ¬ ∃ c, ∀ b, u b ∈ S (book m c b)}
  have lift (n : ℕ) : ∃ en : (Fin n → X) → M n, ∃ de : FiniteSideInformationDecoder n d (M n) X Y,
      1 - finiteSideInformationBlockSuccess P hK en de ≤ (tapeLaw μ (n/k)).real (miss (n/k)) := by
    let : Nonempty (Fin (2^⌈((n/k : ℕ):ℝ)*r⌉₊)) := ⟨⟨0, by positivity⟩⟩
    exact exists_deadline_code_of_chunk_cover P hK hdk (fun j => (S j : Set _)) hS (book (n/k))
  choose en de error using lift
  let size (n : ℕ) := Fintype.card (M n)
  let index (n : ℕ) : M n ≃ Fin (size n) := Fintype.equivFin _
  let enc (n : ℕ) (s : Fin n → X) : Fin (size n) := index n (en n s)
  let dec (n : ℕ) : FiniteSideInformationDecoder n d (Fin (size n)) X Y :=
    fun m => de n ((index n).symm m)
  have lim : Tendsto (fun n => (tapeLaw μ (n/k)).real (miss (n/k))) atTop (𝓝 0) :=
    book_lim.comp (Nat.tendsto_div_const_atTop hk.ne')
  have err_lim : Tendsto (fun n => 1 - finiteSideInformationBlockSuccess P hK (en n) (de n))
      atTop (𝓝 0) :=
    squeeze_zero (fun n => sub_nonneg.mpr
      (finiteSideInformationBlockSuccess_le_one P hK (en n) (de n))) error lim
  refine ⟨size, enc, dec, deadlineCoverMessage_rate (X := X) hk d
      (loss_nonneg.trans above.le) below, ?_⟩
  have success := (tendsto_const_nhds (x := (1:ℝ))).sub err_lim
  simpa [enc, dec, finiteSideInformationBlockSuccess] using success

end SublogLookahead.Systems.Logging
