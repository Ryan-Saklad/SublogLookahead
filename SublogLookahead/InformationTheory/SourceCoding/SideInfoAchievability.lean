module

public import SublogLookahead.InformationTheory.SourceCoding.RandomBinning
public import SublogLookahead.InformationTheory.SourceCoding.ConditionalAEP

@[expose] public section

/-! # Lossless source coding with decoder side information: achievability

For an iid source of pairs `(X, Z)` on finite alphabets, an encoder that sees
only the block `Z^n` and sends `⌈nR⌉` bits, and a decoder that also sees
`X^n`, recover `Z^n` with error probability tending to zero for every rate
`R > H(Z | X)` (`side_info_achievability`). Pairs of zero probability are
allowed.

In Slepian–Wolf terms this is the case in which `X^n` is known to the decoder
outright: it yields the corner point `(H(X), H(Z | X))` of the Slepian–Wolf
region once `X^n` is itself coded at a rate above `H(X)`. The full two-encoder region is
`slepian_wolf_rate_region`. The matching one-encoder converse is
`strong_converse` and the operational rate is `central_rate`.
-/

namespace SublogLookahead.InformationTheory.SourceCoding
open SublogLookahead.Foundations.Sequence (tapeLaw)
open SublogLookahead.Foundations.Probability (eventMass eventMass_def)

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology Function
noncomputable section
variable {X Z : Type*} [Fintype X] [Fintype Z] [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Z]

omit [Fintype X] in
theorem condProb_sum_le (μ : Measure (X × Z)) [IsProbabilityMeasure μ] (x : X) :
    (∑ z, _root_.SublogLookahead.InformationTheory.SourceCoding.condProb μ x z) ≤ 1 := by
  classical
  have hu : (⋃ z : Z, ({(x,z)} : Set (X × Z))) = Prod.fst ⁻¹' {x} := by
    ext ⟨a,b⟩
    simp [eq_comm]
  have hd : Pairwise (Disjoint on (fun z : Z => ({(x,z)} : Set (X × Z)))) := by
    intro a b hab
    simp [hab]
  have h := measureReal_iUnion_fintype (μ := μ) hd (fun z => measurableSet_singleton _)
  rw [hu, ← map_measureReal_apply measurable_fst (measurableSet_singleton _)] at h
  simp only [_root_.SublogLookahead.InformationTheory.SourceCoding.condProb, ← Finset.sum_div, ← h]
  exact div_self_le_one _

private def fiber {n : ℕ} (μ : Measure (X × Z)) (x : Fin n → X) (h : ℝ) :
    Finset (Fin n → Z) := by
  classical
  exact Finset.univ.filter (fun z => (2:ℝ)^(-h) ≤ ∏ i, _root_.SublogLookahead.InformationTheory.SourceCoding.condProb μ (x i) (z i))

omit [Fintype X] in
private theorem fiber_card_le {n : ℕ} (μ : Measure (X × Z)) [IsProbabilityMeasure μ]
    (x : Fin n → X) (h : ℝ) : ((fiber μ x h).card : ℝ) ≤ (2:ℝ)^h := by
  classical
  have hsum : (∑ z : Fin n → Z, ∏ i, _root_.SublogLookahead.InformationTheory.SourceCoding.condProb μ (x i) (z i)) ≤ 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_le_one₀
             (fun i _ => Finset.sum_nonneg fun z _ => div_nonneg measureReal_nonneg measureReal_nonneg)
             (fun i _ => condProb_sum_le μ (x i))
  have hweight : ((fiber μ x h).card : ℝ) * (2:ℝ)^(-h) ≤ 1 := by
    calc _ = ∑ _z ∈ fiber μ x h, (2:ℝ)^(-h) := by simp
         _ ≤ ∑ z ∈ fiber μ x h, ∏ i, _root_.SublogLookahead.InformationTheory.SourceCoding.condProb μ (x i) (z i) :=
           Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp hz).2
         _ ≤ ∑ z : Fin n → Z, ∏ i, _root_.SublogLookahead.InformationTheory.SourceCoding.condProb μ (x i) (z i) :=
           Finset.sum_le_univ_sum_of_nonneg fun z => Finset.prod_nonneg fun i _ =>
             div_nonneg measureReal_nonneg measureReal_nonneg
         _ ≤ 1 := hsum
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv] at hweight
  simpa using (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) h)).mp hweight

private theorem outside_le {n : ℕ} (μ : Measure (X × Z)) [IsProbabilityMeasure μ] (δ : ℝ) :
    eventMass (fun u => (tapeLaw μ n).real {u})
      {u | (fun i => (u i).2) ∉ fiber μ (fun i => (u i).1) ((n:ℝ)*(_root_.SublogLookahead.InformationTheory.SourceCoding.Hbits μ+δ))} ≤
      (tapeLaw μ n).real {u | (n:ℝ)*δ ≤ |_root_.SublogLookahead.InformationTheory.SourceCoding.totalInfo μ u - (n:ℝ)*_root_.SublogLookahead.InformationTheory.SourceCoding.Hbits μ|} := by
  classical
  rw [← _root_.SublogLookahead.InformationTheory.SourceCoding.mass_atoms_eq]
  unfold eventMass
  apply Finset.sum_le_sum
  intro u _
  by_cases hpos : ∀ i, 0 < _root_.SublogLookahead.InformationTheory.SourceCoding.condProb μ (u i).1 (u i).2
  · by_cases hf : (fun i => (u i).2) ∈ fiber μ (fun i => (u i).1) ((n:ℝ)*(_root_.SublogLookahead.InformationTheory.SourceCoding.Hbits μ+δ))
    · simp only [Set.mem_ofPred_eq, hf, not_true_eq_false, ite_false]
      split <;> simp [measureReal_nonneg]
    · have hsmall : (∏ i, _root_.SublogLookahead.InformationTheory.SourceCoding.condProb μ (u i).1 (u i).2) < (2:ℝ)^(-((n:ℝ)*(_root_.SublogLookahead.InformationTheory.SourceCoding.Hbits μ+δ))) := by
        simpa [fiber, not_le] using hf
      rw [← _root_.SublogLookahead.InformationTheory.SourceCoding.rpow_neg_totalInfo μ u hpos] at hsmall
      have hi := (Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp hsmall
      have hdev : (n:ℝ)*δ ≤ |_root_.SublogLookahead.InformationTheory.SourceCoding.totalInfo μ u - (n:ℝ)*_root_.SublogLookahead.InformationTheory.SourceCoding.Hbits μ| := by
        apply le_trans _ (le_abs_self _)
        linarith
      simp [hdev, hf]
  · push Not at hpos
    obtain ⟨i,hi⟩ := hpos
    have hz : _root_.SublogLookahead.InformationTheory.SourceCoding.condProb μ (u i).1 (u i).2 = 0 := le_antisymm hi (div_nonneg measureReal_nonneg measureReal_nonneg)
    have hmass : (tapeLaw μ n).real {u} = 0 := by
      rw [_root_.SublogLookahead.InformationTheory.SourceCoding.atom_block_factor, Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
    simp [hmass]


/-- The fixed-length binary message alphabet at rate R, rounded up to whole bits. -/
abbrev Bins (n : ℕ) (R : ℝ) := Fin (2 ^ ⌈(n:ℝ)*R⌉₊)

/-- Lossless coding with decoder side information: for every rate
`R > H(Z | X)` there are encoders `Z^n → [2^⌈nR⌉]` and decoders
`X^n × [2^⌈nR⌉] → Z^n` whose block error probability under the iid law tends
to zero. -/
theorem side_info_achievability (μ : Measure (X × Z)) [IsProbabilityMeasure μ] {R : ℝ}
    (hR : _root_.SublogLookahead.InformationTheory.SourceCoding.Hbits μ < R) :
    ∃ enc : ∀ n, (Fin n → Z) → Bins n R,
    ∃ dec : ∀ n, (Fin n → X) → Bins n R → (Fin n → Z),
      Tendsto (fun n => (tapeLaw μ n).real
        {u | dec n (fun i => (u i).1) (enc n (fun i => (u i).2)) ≠ (fun i => (u i).2)})
        atTop (𝓝 0) := by
  classical
  let δ := (R - _root_.SublogLookahead.InformationTheory.SourceCoding.Hbits μ)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let q : ℝ := 2 ^ (-δ)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hδ)
  have : Nonempty Z := (nonempty_of_isProbabilityMeasure μ).map Prod.snd
  have bound (n : ℕ) :
      ∃ enc : (Fin n → Z) → Bins n R,
      ∃ dec : (Fin n → X) → Bins n R → (Fin n → Z),
        (tapeLaw μ n).real
          {u | dec (fun i => (u i).1) (enc (fun i => (u i).2)) ≠ (fun i => (u i).2)} ≤
        (tapeLaw μ n).real {u | (n:ℝ)*δ ≤ |_root_.SublogLookahead.InformationTheory.SourceCoding.totalInfo μ u - (n:ℝ)*_root_.SublogLookahead.InformationTheory.SourceCoding.Hbits μ|} + q^n := by
    let t : ℝ := (n:ℝ)*(_root_.SublogLookahead.InformationTheory.SourceCoding.Hbits μ + δ)
    let μn := tapeLaw μ n
    have hnorm : ∑ u, μn.real {u} = 1 := by simp [μn]
    obtain ⟨f,g,h⟩ := _root_.SublogLookahead.InformationTheory.SourceCoding.binning_achievability (M := Bins n R) (fun u => μn.real {u})
      ⟨fun _ => measureReal_nonneg, hnorm⟩ (fun u i => (u i).1) (fun u i => (u i).2)
      (fun x => fiber μ x t) ((2:ℝ)^t) (fun x => fiber_card_le μ x t)
    rw [_root_.SublogLookahead.InformationTheory.SourceCoding.mass_atoms_eq] at h
    refine ⟨f,g, h.trans (add_le_add (outside_le μ δ) ?_)⟩
    have hn : (2:ℝ)^(n*R) ≤ Fintype.card (Bins n R) := by
      change _ ≤ (Fintype.card (Fin _) : ℝ)
      rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    calc (2:ℝ)^t / Fintype.card (Bins n R) ≤ (2:ℝ)^t / (2:ℝ)^((n:ℝ)*R) :=
           div_le_div_of_nonneg_left (Real.rpow_nonneg (by norm_num) _) (by positivity) hn
         _ = q^n := by
           rw [← Real.rpow_sub (by norm_num : (0:ℝ)<2), ← Real.rpow_natCast q n,
             ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
           congr 1
           dsimp [t,δ]
           ring
  choose enc dec h using bound
  refine ⟨enc, dec, squeeze_zero (fun n => measureReal_nonneg) h ?_⟩
  have hg : Tendsto (fun n : ℕ => q^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _) hq
  simpa using (_root_.SublogLookahead.InformationTheory.SourceCoding.deviation μ hδ).add hg

end

/-- Rounding a nonnegative bit rate up to a whole number of bits fits every strictly
larger rate budget at all sufficiently large blocklengths. -/
theorem bins_rate {R S : ℝ} (hR : 0 ≤ R) (h : R < S) :
    ∀ᶠ n : ℕ in atTop, (Fintype.card (_root_.SublogLookahead.InformationTheory.SourceCoding.Bins n R) : ℝ) ≤ (2:ℝ)^((n:ℝ)*S) := by
  filter_upwards [eventually_ge_atTop ⌈1/(S-R)⌉₊] with n hn
  have hn' : 1/(S-R) ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hgap := (div_le_iff₀ (sub_pos.mpr h)).mp hn'
  have hceil := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) hR)
  change (Fintype.card (Fin _) : ℝ) ≤ _
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end SublogLookahead.InformationTheory.SourceCoding
