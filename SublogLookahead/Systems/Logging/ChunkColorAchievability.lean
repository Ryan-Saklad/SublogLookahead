module

public import SublogLookahead.Systems.Logging.ChunkColorRecovery
public import SublogLookahead.Systems.Logging.FiniteSourceLookaheadLaw
public import SublogLookahead.InformationTheory.SourceCoding.SideInfoAchievability

@[expose] public section

/-! The entropy rate of a fixed proper channel coloring is achievable with its block deadline. -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Filter Foundations.Probability
open Foundations.Divergence (entropyBits)
open Foundations.Sequence (tapeLaw)
open InformationTheory.SourceCoding
open scoped ProbabilityTheory Topology

/-- The template index and the d extra letters per full chunk fit any strictly
larger rate after accounting for rounding and the last incomplete chunk. -/
theorem deadlineCoverMessage_rate {X : Type*} [Fintype X] [Nonempty X]
    {k : ℕ} (hk : 0 < k) (d : ℕ) {r R : ℝ} (hr : 0 ≤ r)
    (hR : r + (d : ℝ) * Real.logb 2 (Fintype.card X) < (k : ℝ) * R) :
    ∀ᶠ n : ℕ in atTop, (Fintype.card (DeadlineCoverMessage X n k d
      (Fin (2 ^ ⌈((n / k : ℕ) : ℝ) * r⌉₊))) : ℝ) ≤ (2 : ℝ)^((n : ℝ)*R) := by
  classical
  let a := (Fintype.card X : ℝ)
  let l := Real.logb 2 a
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast Fintype.card_pos (α := X)
  have h1 : 1 ≤ a := by
    dsimp [a]
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := X))
  have hl : 0 ≤ l := Real.logb_nonneg (by norm_num) h1
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let rFull := r + (d : ℝ) * l
  have hFull : 0 ≤ rFull := add_nonneg hr (mul_nonneg (Nat.cast_nonneg _) hl)
  let slack := R - rFull/(k : ℝ)
  have hs : 0 < slack := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ hk').2 (by simpa [rFull, l, a, mul_comm] using hR)
  filter_upwards [eventually_ge_atTop ⌈(1 + (k : ℝ) * l) / slack⌉₊] with n hn
  have hle : (1 + (k : ℝ) * l) / slack ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have enough := (div_le_iff₀ hs).1 hle
  have hblocks : ((n/k : ℕ) : ℝ) ≤ (n : ℝ)/(k : ℝ) :=
    (le_div_iff₀ hk').2 (by exact_mod_cast Nat.div_mul_le_self n k)
  have htail : ((n%k : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Nat.mod_lt n hk).le
  let m := ((n/k : ℕ) : ℝ)
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ m*r by positivity)
  have hexp : (⌈m*r⌉₊ : ℝ) + ((d * (n/k) : ℕ) : ℝ) * l +
      ((n%k : ℕ) : ℝ) * l ≤ (n : ℝ) * R := by
    have hblock := mul_le_mul_of_nonneg_right hblocks hFull
    have htail' := mul_le_mul_of_nonneg_right htail hl
    have hsum : m * r + ((d * (n/k) : ℕ) : ℝ)*l = m * rFull := by
      dsimp [m, rFull]
      push_cast
      ring
    change m * rFull ≤ (n : ℝ) / (k : ℝ) * rFull at hblock
    rw [div_mul_eq_mul_div, mul_div_assoc] at hblock
    dsimp [slack] at enough
    linarith only [ceil, htail', hblock, enough, hsum]
  have expCard (j : ℕ) : a ^ j = (2 : ℝ)^((j : ℝ) * l) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) ha,
      Real.rpow_natCast]
  change (Fintype.card (Fin (2^⌈m*r⌉₊) ×
    (Fin (n/k) → Fin d → X) × (Fin (n%k) → X)) : ℝ) ≤ _
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  change (2 : ℝ)^⌈m*r⌉₊ * ((a^d)^(n/k : ℕ) * a^(n%k : ℕ)) ≤ _
  rw [← pow_mul, expCard, expCard (n%k), ← Real.rpow_natCast, ← mul_assoc,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

private theorem chunkColorMessage_rate {X : Type*} [Fintype X] [Nonempty X]
    {k : ℕ} (hk : 0 < k) {r R : ℝ} (hr : 0 ≤ r) (hR : r < (k : ℝ) * R) :
    ∀ᶠ n : ℕ in atTop, (Fintype.card (ChunkColorMessage X n k r) : ℝ) ≤
      (2 : ℝ)^((n : ℝ)*R) := by
  simpa [DeadlineCoverMessage, ChunkColorMessage, Fintype.card_prod, Fintype.card_fun] using
    deadlineCoverMessage_rate (X := X) hk 0 hr (by simpa using hR)

/-- Compress the iid color tape without side information. On correct color tapes every
source coordinate is recovered by its own chunk deadline. -/
theorem finiteChunkColorAchievability : FiniteChunkColorAchievability := by
  classical
  intro X Y C _ _ _ _ _ _ _ _ _ P _ K hK k hk color R rate
  have : Nonempty X := nonempty_of_isProbabilityMeasure P
  let paint (s : Fin k → X) : C := color s
  let Q := (tapeLaw P k).map paint
  have hpaint : Measurable paint := measurable_of_finite _
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hpaint.aemeasurable).2 inferInstance
  let pair (c : C) : Unit × C := ((),c)
  have hpair : Measurable pair := measurable_of_finite _
  let ν := Q.map pair
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).2 inferInstance
  have bits_eq : Hbits ν = bits Q := Hbits_const_eq_bits Q
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have gap : bits Q < (k : ℝ) * R := by
    have h := (div_lt_iff₀ hk').1 rate
    simpa [bits, Q, paint, mul_comm] using h
  let r := (bits Q + (k : ℝ) * R)/2
  have hrate : Hbits ν < r := by
    rw [bits_eq]
    dsimp [r]
    linarith
  have hr : r < (k : ℝ) * R := by
    dsimp [r]
    linarith
  obtain ⟨f, g, hg⟩ := side_info_achievability ν hrate
  let enc (n : ℕ) := encodeChunkColors color (f (n/k))
  let dec (n : ℕ) := decodeChunkColors (Y := Y) color (g (n/k) (fun _ => ()))
  refine ⟨r, enc, dec, chunkColorMessage_rate hk ((Hbits_nonneg ν).trans hrate.le) hr, ?_⟩
  let μ := P ⊗ₘ hK.toKernel
  let good (n : ℕ) : Set (Fin n → X × Y) :=
    {w | ∀ i, dec n (enc n (fun j => (w j).1)) i (fun j _ => (w j).2) = (w i).1}
  let colorError (m : ℕ) : Set (Fin m → Unit × C) :=
    {u | g m (fun j => (u j).1) (f m (fun j => (u j).2)) ≠ (fun j => (u j).2)}
  have hbound (n : ℕ) : 1 - (tapeLaw μ n).real (good n) ≤
      (tapeLaw ν (n/k)).real (colorError (n/k)) := by
    let fst (w : Fin n → X × Y) (i : Fin n) := (w i).1
    let chunks (x : Fin n → X) := replayChunk (k := k) x
    let colors (b : Fin (n/k) → Fin k → X) (j : Fin (n/k)) := pair (paint (b j))
    have source : MeasurePreserving fst (tapeLaw μ n) (tapeLaw P n) :=
      tapeLaw_compProd_measurePreserving_source P hK.toKernel n
    have split : MeasurePreserving chunks (tapeLaw P n) (tapeLaw (tapeLaw P k) (n/k)) :=
      ⟨measurable_of_finite _, map_replayChunks P n k⟩
    have painted : MeasurePreserving colors (tapeLaw (tapeLaw P k) (n/k)) (tapeLaw ν (n/k)) := by
      refine ⟨measurable_of_finite _, ?_⟩
      have h₂ : (tapeLaw P k).map (pair ∘ paint) = ν := (Measure.map_map hpair hpaint).symm
      change (tapeLaw (tapeLaw P k) (n/k)).map (fun b j => (pair ∘ paint) (b j)) =
        Measure.pi (fun _ : Fin (n/k) => ν)
      rw [← h₂]
      exact Measure.pi_map_pi (fun _ => (hpair.comp hpaint).aemeasurable)
    let lift := colors ∘ chunks ∘ fst
    have hlift : MeasurePreserving lift (tapeLaw μ n) (tapeLaw ν (n/k)) :=
      painted.comp (split.comp source)
    rw [← hlift.map_eq, map_measureReal_apply hlift.measurable (Set.toFinite _).measurableSet,
      ← probReal_univ (μ := tapeLaw μ n), ← measureReal_compl (Set.toFinite _).measurableSet]
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [tapeLaw_compProd_ae_positive P hK n] with w hw hbad
    intro hc
    apply hbad
    intro i
    exact decodeChunkColors_eq color (f (n/k)) (g (n/k) (fun _ => ()))
      (fst w) (fun j => (w j).2) (fun j => (hw j).1) (fun j => (hw j).2) hc i
  have hc : Tendsto (fun n => (tapeLaw ν (n/k)).real (colorError (n/k))) atTop (𝓝 0) :=
    hg.comp (Nat.tendsto_div_const_atTop hk.ne')
  have herr : Tendsto (fun n => 1 - (tapeLaw μ n).real (good n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sub_nonneg.mpr measureReal_le_one) hbound hc
  have tout := tendsto_const_nhds (x := (1 : ℝ)) |>.sub herr
  simpa [finiteSideInformationBlockSuccess, good, μ] using tout

end SublogLookahead.Systems.Logging
