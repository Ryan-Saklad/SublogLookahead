module

public import SublogLookahead.Systems.Logging.LookaheadPackingConverseStatement
public import SublogLookahead.Systems.Logging.LookaheadReferenceRows
public import SublogLookahead.Systems.Logging.PairwiseLookaheadBlocks
public import SublogLookahead.Systems.Logging.GraphPackingBudgetStatement
public import SublogLookahead.InformationTheory.Divergence.InterleavedKL
public import SublogLookahead.InformationTheory.GraphEntropy.PackingTypicality
public import SublogLookahead.InformationTheory.SourceCoding.SuccessConditionedEntropy
public import SublogLookahead.Foundations.Probability.MassOverlap

@[expose] public section

/-! # Empirical graph packing bounds arbitrary deadline replay codes -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory ProbabilityTheory Finset
open Foundations.Execution (Prefix restrict)
open Foundations.Divergence Foundations.Probability Foundations.Sequence
open InformationTheory.GraphEntropy InformationTheory.SourceCoding
open InformationTheory.Divergence (observationMass observationMass_eq_pushMass)
open scoped Classical ProbabilityTheory

noncomputable section

private def splitBlock (e d : ℕ) (X : Type*) :
    (Fin (e + d) → X) ≃ (Fin d → X) × (Fin e → X) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl X)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ X).trans (Equiv.prodComm _ _))

private def splitTape (n e d : ℕ) (X : Type*) :
    (Fin n → X) ≃ ((Fin (n / (e + d)) → (Fin d → X) × (Fin e → X)) ×
      (Fin (n % (e + d)) → X)) :=
  (replayChunkSplit n e d X).trans
    (Equiv.prodCongr (Equiv.piCongrRight fun _ => Equiv.prodComm _ _) (Equiv.refl _))

private theorem splitTape_block {X : Type*} {n e d : ℕ}
    (s : Fin n → X) (b : Fin (n / (e + d))) :
    (splitTape n e d X s).1 b = splitBlock e d X (replayChunk s b) := rfl

private def asPrefix {A : Type*} {B : ℕ} (b : Fin B) (p : Fin b.val → A) :
    Prefix (fun _ : Fin B => A) b :=
  fun j h => p ⟨j.val, h⟩

private theorem asPrefix_inj {A : Type*} {B : ℕ} (b : Fin B) :
    Function.Injective (asPrefix (A := A) b) := by
  intro p q eq
  funext j
  exact congrFun (congrFun eq (j.castLE b.isLt.le)) j.isLt

private theorem asPrefix_restrict {A : Type*} {B : ℕ} (b : Fin B) (p : Fin B → A) :
    asPrefix b (fun j => p (j.castLE b.isLt.le)) = restrict p b := rfl

private theorem pushMass_atoms_fiber {Ω A : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → A) (a : A) :
    observationMass f (fun ω => μ.real {ω}) a = μ.real {ω | f ω = a} := by
  rw [← mass_atoms_eq μ {ω | f ω = a}, observationMass_eq_pushMass, pushMass, eventMass_def] <;> rfl

private theorem overlap_splitBlock {X Y : Type*} [Fintype Y] {K : X → Y → ℝ}
    (hK : IsRowStochastic K) {e d : ℕ} (v : Fin d → X) (z z' : Fin e → X) {β : ℝ}
    (hβ : 0 ≤ β) (overlap : ∀ i, β ≤ massOverlap (K (z i)) (K (z' i))) :
    β ^ e ≤ massOverlap
      (fun y : Fin (e + d) → Y => ∏ j, K ((splitBlock e d X).symm (v,z) j) (y j))
      (fun y : Fin (e + d) → Y => ∏ j, K ((splitBlock e d X).symm (v,z') j) (y j)) := by
  let x := (splitBlock e d X).symm (v,z)
  let x' := (splitBlock e d X).symm (v,z')
  have eq : (∏ j, massOverlap (K (x j)) (K (x' j))) =
      ∏ i : Fin e, massOverlap (K (z i)) (K (z' i)) := by
    rw [← Fintype.prod_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.prod_sum_type]
    have early (s : Fin (e+d) → X) (i : Fin e) :
        ((splitBlock e d X) s).2 i = s (finSumFinEquiv (.inl i)) := rfl
    have late (s : Fin (e+d) → X) (i : Fin d) :
        ((splitBlock e d X) s).1 i = s (finSumFinEquiv (.inr i)) := rfl
    simp only [← early, ← late, x, x', Equiv.apply_symm_apply]
    have self (a : X) : massOverlap (K a) (K a) = 1 := by
      simpa [massOverlap] using hK.sum_eq_one a
    simp [self]
  calc
    β ^ e = ∏ _i : Fin e, β := by simp
    _ ≤ ∏ i : Fin e, massOverlap (K (z i)) (K (z' i)) :=
      prod_le_prod₀ (fun _ _ => hβ) fun i _ => overlap i
    _ = _ := eq.symm
    _ ≤ _ := prod_massOverlap_le (fun j => hK.nonneg (x j)) (fun j => hK.nonneg (x' j))

universe u v w

set_option maxHeartbeats 2000000 in
theorem finite_side_information_packing_converse_of_budget
    (budget : GraphPackingWordBudget.{max u v, w, u, u, v, u}) :
    FiniteSideInformationPackingConverse.{u, v, w} := by
  intro X Y M _ _ _ _ _ _ _ P _ K hK n e d he enc dec G edges β τ hβ hτ floor A hA pack
  dsimp only
  intro hσ
  let B := n / (e + d)
  let μ := tapeLaw (P ⊗ₘ hK.toKernel) n
  let g := pairwiseLookaheadGroupedMap (X := X) (Y := Y) n (e + d)
  let ν := pairwiseLookaheadGroupedLaw P hK.toKernel n (e + d)
  let Ω := Fin n → X × Y
  let word (ω : Ω) := (g ω).1
  let side (ω : Ω) := (g ω).2
  let split := splitTape n e d X
  let source (ω : Ω) := (split (word ω)).1
  let tail (ω : Ω) := (split (word ω)).2
  let message (ω : Ω) := enc (word ω)
  let success : Set Ω := {ω | ∀ i, dec (message ω) i (fun j _ => (ω j).2) = (ω i).1}
  let σ := μ.real success
  change 0 < σ at hσ
  let p (ω : Ω) := μ.real {ω}
  let q (ω : Ω) := if ω ∈ success then p ω / σ else 0
  have hp : IsProbVec p := isProbVec_measureReal μ
  have hq : IsProbVec q := by
    refine ⟨fun ω => by by_cases h : ω ∈ success <;> simp [q, h, div_nonneg (hp.nonneg _) hσ.le], ?_⟩
    calc
      ∑ ω, q ω = eventMass p success / σ := by
        rw [eventMass_def, sum_div]
        exact sum_congr rfl <| fun ω _ => by by_cases h : ω ∈ success <;> simp [q, h]
      _ = 1 := by rw [show eventMass p success = σ from mass_atoms_eq μ success, div_self hσ.ne']
  have dom (ω : Ω) : σ * q ω ≤ p ω := by
    by_cases h : ω ∈ success
    · rw [show q ω = p ω / σ by simp [q, h], mul_div_cancel₀ _ hσ.ne']
    · simpa [q, h] using hp.nonneg ω
  have hNX : Nonempty X := nonempty_of_isProbabilityMeasure P
  have hNY : Nonempty Y := (show IsProbVec (K (Classical.choice hNX)) from hK _).nonempty
  have hNM : Nonempty M := ⟨enc (fun _ => Classical.choice hNX)⟩
  let Kblock (x : (Fin d → X) × (Fin e → X)) (y : Fin (e + d) → Y) :=
    ∏ j, K ((splitBlock e d X).symm x j) (y j)
  have hKblock : IsRowStochastic Kblock := by
    intro x
    refine ⟨fun y => prod_nonneg fun _ _ => hK.nonneg _ _, ?_⟩
    unfold Kblock
    rw [← Fintype.prod_sum]
    simp only [hK.sum_eq_one, prod_const_one]
  let core (b : Fin B) (ω : Ω) :=
    (message ω, fun j : Fin b.val => source ω (j.castLE b.isLt.le))
  let pastSide (b : Fin B) (ω : Ω) := fun j : Fin b.val => side ω (j.castLE b.isLt.le)
  let hist (b : Fin B) (ω : Ω) := (core b ω, pastSide b ω)
  let present (b : Fin B) (ω : Ω) := (hist b ω, source ω b)
  let pastX (b : Fin B) (x : Fin b.val → (Fin d → X) × (Fin e → X)) :=
    asPrefix b (fun j => (splitBlock e d X).symm (x j))
  let fiber (b : Fin B) (c : M × (Fin b.val → (Fin d → X) × (Fin e → X))) :=
    {s : Fin n → X | enc s = c.1 ∧ restrict (replayChunk s) b = pastX b c.2}
  have hmap (S : Set ((Fin n → X) × (Fin B → Fin (e + d) → Y))) :
      μ.real (g ⁻¹' S) = ν.real S := by
    exact (map_measureReal_apply (measurable_pairwiseLookaheadGroupedMap n (e + d))
      (Set.toFinite S).measurableSet).symm
  have sourceFiber (b : Fin B) (c) (ω : Ω) : core b ω = c ↔ word ω ∈ fiber b c := by
    rcases c with ⟨m,x⟩
    change (message ω, _) = (m,x) ↔ _
    rw [Prod.mk.injEq]
    change message ω = m ∧ _ ↔ message ω = m ∧ _
    apply and_congr_right
    intro _
    rw [show restrict (replayChunk (word ω)) b =
        asPrefix b (fun j => (splitBlock e d X).symm (source ω (j.castLE b.isLt.le))) by
      rw [← asPrefix_restrict]
      congr 1
      funext j
      rw [show source ω (j.castLE b.isLt.le) =
        (splitTape n e d X (word ω)).1 (j.castLE b.isLt.le) from rfl,
        splitTape_block, Equiv.symm_apply_apply]]
    constructor
    · rintro rfl
      rfl
    · intro h
      funext j
      exact (splitBlock e d X).symm.injective (congrFun (asPrefix_inj b h) j)
  have sideFiber (b : Fin B) (y : Fin b.val → Fin (e + d) → Y) (ω : Ω) :
      pastSide b ω = y ↔ restrict (side ω) b = asPrefix b y := by
    change pastSide b ω = y ↔ asPrefix b (pastSide b ω) = asPrefix b y
    exact ⟨congrArg (asPrefix b), fun eq => asPrefix_inj b eq⟩
  have blockFiber (b : Fin B) (x : (Fin d → X) × (Fin e → X)) (ω : Ω) :
      source ω b = x ↔ replayChunk (word ω) b = (splitBlock e d X).symm x := by
    change (splitTape _ _ _ _ (word ω)).1 b = x ↔ _
    rw [splitTape_block, ← Equiv.eq_symm_apply]
  have rows (b : Fin B) (c : M × (Fin b.val → (Fin d → X) × (Fin e → X))) :=
    exists_groupedLaw_source_row P hK.toKernel b (pastX b c.2) (fiber b c) (fun _ hs => hs.2)
  choose row hrow row_eq using rows
  let sourceRow (b : Fin B) (c) (x : (Fin d → X) × (Fin e → X)) :=
    row b c ((splitBlock e d X).symm x)
  have hsourceRow (b : Fin B) : IsRowStochastic (sourceRow b) := by
    intro c
    exact ⟨fun _ => (hrow b c).nonneg _, ((splitBlock e d X).symm.sum_comp (row b c)).trans
      (hrow b c).sum_eq_one⟩
  have histLaw (b : Fin B) (c) (y : Fin b.val → Fin (e + d) → Y) :
      observationMass (hist b) p (c,y) =
        ν.real {u | u.1 ∈ fiber b c ∧ restrict u.2 b = asPrefix b y} := by
    rw [pushMass_atoms_fiber μ, ← hmap]
    congr 1
    ext ω
    change (hist b ω = (c,y)) ↔ _
    simp only [hist, Prod.mk.injEq, Set.mem_preimage, Set.mem_ofPred_eq, sourceFiber, sideFiber]; rfl
  have presentLaw (b : Fin B) (c) (y : Fin b.val → Fin (e + d) → Y) (x) :
      observationMass (present b) p ((c,y),x) =
        ν.real {u | (u.1 ∈ fiber b c ∧ replayChunk u.1 b = (splitBlock e d X).symm x) ∧
          restrict u.2 b = asPrefix b y} := by
    rw [pushMass_atoms_fiber μ, ← hmap]
    congr 1
    ext ω
    change (present b ω = ((c,y),x)) ↔
      (word ω ∈ fiber b c ∧ replayChunk (word ω) b = (splitBlock e d X).symm x) ∧
        restrict (side ω) b = asPrefix b y
    simp only [present, hist, Prod.mk.injEq, sourceFiber, sideFiber, blockFiber]; tauto
  have pres (b : Fin B) (c) (x) :
      observationMass (present b) p (c,x) = observationMass (hist b) p c * sourceRow b c.1 x := by
    rcases c with ⟨c,y⟩
    rw [presentLaw, histLaw]
    exact row_eq b c (asPrefix b y) ((splitBlock e d X).symm x)
  have sideRow (b : Fin B) (c) (y) :
      observationMass (fun ω => (present b ω, side ω b)) p (c,y) =
        observationMass (present b) p c * Kblock c.2 y := by
    obtain ⟨⟨c, histY⟩, x⟩ := c
    let f := {s | s ∈ fiber b c ∧ replayChunk s b = (splitBlock e d X).symm x}
    rw [pushMass_atoms_fiber μ, presentLaw]
    have ev :
        {ω | (present b ω, side ω b) = (((c,histY),x),y)} =
          g ⁻¹' {u | u.1 ∈ f ∧ restrict u.2 b = asPrefix b histY ∧ u.2 b ∈ ({y} : Set _)} := by
      ext ω
      change (present b ω, side ω b) = (((c,histY),x),y) ↔
        (word ω ∈ fiber b c ∧ replayChunk (word ω) b = (splitBlock e d X).symm x) ∧
          restrict (side ω) b = asPrefix b histY ∧ side ω b ∈ ({y} : Set _)
      simp only [present, hist, Prod.mk.injEq, sourceFiber, sideFiber, blockFiber, Set.mem_singleton_iff]; tauto
    rw [ev, hmap, groupedLaw_side_row P hK.toKernel b _ _ f (fun _ hs => hs.1.2)
      ((splitBlock e d X).symm x) (fun _ hs => hs.2)]
    congr 1
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact prod_congr rfl fun j _ => hK.toKernel_real_singleton _ _
  let decode (b : Fin B)
      (c : (M × (Fin b.val → (Fin d → X) × (Fin e → X))) × (Fin b.val → Fin (e + d) → Y))
      (_ : Fin d → X) (y : Fin (e + d) → Y) :=
    replayEarlyDecode dec c.1.1 b (asPrefix b c.2) y
  have correct (b : Fin B) (ω : Ω) (hqω : 0 < q ω) :
      decode b (hist b ω) (source ω b).1 (side ω b) = (source ω b).2 := by
    have h : ω ∈ success := by
      by_contra hn
      simp [q, hn] at hqω
    funext i
    change replayEarlyDecode dec (message ω) b (asPrefix b (pastSide b ω)) (side ω b) i = _
    rw [show asPrefix b (pastSide b ω) = restrict (replayChunk (fun j => (ω j).2)) b from rfl]
    change replayEarlyDecode dec (message ω) b (restrict (replayChunk (fun j => (ω j).2)) b)
      (replayChunk (fun j => (ω j).2) b) i = _
    rw [replayEarlyDecode_eq]
    exact h (replayChunkIndex n (e + d) (.inl (b, Fin.castAdd d i)))
  let a := 2 * (Fintype.card X : ℝ) * Real.exp (-(2 * (e : ℝ) * τ^2))
  let T := supportedEmpiricalPackingTypical P e τ
  have wordLaw : μ.map word = tapeLaw P n := by
    have gm : Measurable g := measurable_pairwiseLookaheadGroupedMap n (e + d)
    change μ.map (Prod.fst ∘ g) = tapeLaw P n
    rw [← Measure.map_map measurable_fst gm]
    exact pairwiseLookaheadGroupedLaw_source P hK.toKernel n (e+d)
  have fstLaw : (P ⊗ₘ hK.toKernel).map Prod.fst = P := Measure.fst_compProd P hK.toKernel
  have wordAtom (s : Fin n → X) : observationMass word p s = (tapeLaw P n).real {s} := by
    rw [pushMass_atoms_fiber μ, ← wordLaw]
    exact (map_measureReal_apply
      (measurable_fst.comp (measurable_pairwiseLookaheadGroupedMap n (e + d)))
      (measurableSet_singleton _)).symm
  have supported (ω : Ω) (h : 0 < p ω) (i : Fin n) : 0 < P.real {word ω i} := by
    have hpoint : p ω ≤ (tapeLaw P n).real {word ω} := by
      rw [← wordAtom, pushMass_atoms_fiber μ]
      exact measureReal_mono (Set.singleton_subset_iff.mpr rfl)
    rw [← tapeLaw_map_eval P i,
      map_measureReal_apply (measurable_pi_apply i) (measurableSet_singleton _)]
    exact h.trans_le (hpoint.trans (measureReal_mono (Set.singleton_subset_iff.mpr rfl)))
  have atypical (b : Fin B) : eventMass p {ω | (source ω b).2 ∉ T} ≤ a := by
    let select (i : Fin e) := replayChunkIndex n (e + d) (.inl (b, Fin.castAdd d i))
    have injective : Function.Injective select := by
      intro i j eq
      have h := (replayChunkIndex n (e + d)).injective eq
      simpa only [Sum.inl.injEq, Prod.mk.injEq, true_and, Fin.castAdd_inj] using h
    have basic := empiricalPackingTypical_tape_projection_compl_le
      (P ⊗ₘ hK.toKernel) Prod.fst measurable_fst select injective he hτ
    rw [fstLaw] at basic
    apply le_trans _ basic
    rw [← mass_atoms_eq μ]
    simp only [eventMass_def, Set.mem_ofPred_eq]
    apply sum_le_sum
    intro ω _
    by_cases h : 0 < p ω
    · have hs : ∀ i, 0 < P.real {((source ω b).2 i)} := fun i => supported ω h (select i)
      have eq : (fun i => ((ω (select i)).1)) = (source ω b).2 := rfl
      by_cases ht : (source ω b).2 ∈ empiricalPackingTypical P e τ <;>
        simp [eq, T, supportedEmpiricalPackingTypical, hs, ht, p]
    · have hzero : p ω = 0 := le_antisymm (le_of_not_gt h) (hp.nonneg _)
      simp only [hzero, ite_self]
      split <;> first | exact le_rfl | exact measureReal_nonneg
  have adjacent (b : Fin B) (c) (v) (z z' : Fin e → X) :
      0 < observationMass (present b) q (c,(v,z)) →
      0 < observationMass (present b) q (c,(v,z')) →
      G.Adj z z' → β^e ≤ massOverlap (Kblock (v,z)) (Kblock (v,z')) := by
    intro _ _ h
    exact overlap_splitBlock hK v z z' hβ.le fun i => floor _ _ (edges h i)
  have upper := budget B message source side tail q p hq hp hσ dom
    sourceRow Kblock hsourceRow hKblock pres sideRow decode correct G T hA pack (pow_pos hβ e)
    adjacent atypical
  have qword : IsProbVec (pushMass word q) :=
    ⟨pushMass_nonneg word hq.nonneg, (pushMass_sum word q).trans hq.sum_eq_one⟩
  have hwdom (s) : σ * pushMass word q s ≤ (tapeLaw P n).real {s} := by
    have hbound : σ * pushMass word q s ≤ pushMass word p s := by
      rw [pushMass, pushMass, mul_sum]
      exact sum_le_sum fun ω _ => by by_cases h : word ω = s <;> simp [h, dom]
    calc
      _ ≤ pushMass word p s := hbound
      _ = observationMass word p s := congrFun (observationMass_eq_pushMass word p).symm s
      _ = _ := wordAtom s
  have lower := iid_entropy_lower_of_domination P hσ qword hwdom
  have entEq : entropy (pushMass (fun ω => (source ω, tail ω)) q) = entropy (pushMass word q) :=
    entropy_pushMass_comp_equiv word split q
  change entropy (observationMass (fun ω => (source ω, tail ω)) q) ≤ _ at upper
  rw [observationMass_eq_pushMass, entEq] at upper
  have klBound := kl_le_log_inv_of_domination hq hσ dom
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at upper
  let L := Real.log (Fintype.card X)
  let C := max 1 (2 * (e : ℝ) * L / β^e)
  let D := Real.log (1 / σ)
  let base := Real.log (Fintype.card M) + (B : ℝ) * (Real.log 2 + Real.log A) +
    ((B : ℝ) * d + (n % (e + d) : ℕ)) * L + (e : ℝ) * L * ((B : ℝ) * a / σ)
  let V := Real.sqrt (n * ProbabilityTheory.variance (fun x => -Real.log (P.real {x})) P / σ)
  change (n : ℝ) * entropy (fun x => P.real {x}) ≤ base + (1 + C) * D + V
  change (n : ℝ) * entropy (fun x => P.real {x}) - V - D ≤ entropy (pushMass word q) at lower
  have upper' : entropy (pushMass word q) ≤ base + C * kl q p := by
    refine upper.trans_eq ?_
    dsimp only [base, C, L]
    rw [← mul_assoc (2 : ℝ) (e : ℝ) (Real.log (Fintype.card X))]
    ring
  have pen : C * kl q p ≤ C * D :=
    mul_le_mul_of_nonneg_left klBound (zero_le_one.trans (le_max_left 1 _))
  calc
    _ ≤ entropy (pushMass word q) + D + V := by linarith only [lower]
    _ ≤ (base + C * kl q p) + D + V := add_le_add (add_le_add upper' le_rfl) le_rfl
    _ ≤ (base + C * D) + D + V := add_le_add (add_le_add (add_le_add le_rfl pen) le_rfl) le_rfl
    _ = _ := by ring

end
end SublogLookahead.Systems.Logging
