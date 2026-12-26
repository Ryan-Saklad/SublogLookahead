module

public import SublogLookahead.Systems.Logging.PairwiseLookaheadOverlap
public import SublogLookahead.Systems.Logging.PairwiseLookaheadGroupedLaw
public import SublogLookahead.Systems.Logging.BlockwiseReplayProbability
public import SublogLookahead.Systems.Logging.BlockwisePrefixPredictionStatement
public import SublogLookahead.InformationTheory.GraphEntropy.OverlapDecoding
public import SublogLookahead.InformationTheory.SourceCoding.SideInfoFixedLength
public import SublogLookahead.Foundations.Choice.ArgmaxCore

@[expose] public section

/-! A finite block-success bound from pairwise overlap and blockwise MAP prediction. -/

namespace SublogLookahead.Systems.Logging

open MeasureTheory Finset
open Foundations.Probability
open Foundations.Choice (chooseMax chooseMax_max)
open Foundations.Execution (Prefix restrict)
open Foundations.Sequence (tapeLaw)
open InformationTheory.GraphEntropy (overlap_le_mean_decoding_error)
open InformationTheory.SourceCoding (mass_atoms_eq)
open scoped Classical Function ProbabilityTheory

private theorem real_mass_partition_source {S T : Type*} [Fintype S] [Fintype T]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace T] [MeasurableSingletonClass T]
    (μ : Measure (S × T)) [IsProbabilityMeasure μ] (E : Set (S × T)) :
    μ.real E = ∑ s : S, μ.real ({s} ×ˢ {t | (s, t) ∈ E}) := by
  let fiber (s : S) : Set (S × T) := {s} ×ˢ {t | (s, t) ∈ E}
  have hd : Pairwise (Disjoint on fiber) := by
    intro a b hab
    change Disjoint (fiber a) (fiber b)
    rw [Set.disjoint_left]
    rintro x ⟨ha, _⟩ ⟨hb, _⟩
    exact hab ((Set.mem_singleton_iff.mp ha).symm.trans (Set.mem_singleton_iff.mp hb))
  have he : (⋃ s, fiber s) = E := by
    ext x
    simp [fiber, Set.mem_prod]
  rw [← measureReal_iUnion_fintype (μ := μ) hd (fun _ => (Set.toFinite _).measurableSet), he]

private theorem replayChunk_eq_of_split_eq {X : Type*} {n early d : ℕ}
    (s t : Fin n → X) (b : Fin (n / (early + d)))
    (h : (replayChunkSplit n early d X s).1 b = (replayChunkSplit n early d X t).1 b) :
    replayChunk s b = replayChunk t b := by
  funext j
  obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := early) (n := d)).surjective j
  cases z with
  | inl j =>
      exact congrFun (congrArg Prod.fst h) j
  | inr j =>
      exact congrFun (congrArg Prod.snd h) j

private theorem pairwiseSideRow_atom {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {K : X → Y → ℝ} (hK : IsRowStochastic K) {n L : ℕ}
    (s : Fin n → X) (i : Fin (n/L)) (y : Fin L → Y) :
    (pairwiseLookaheadSideRow hK.toKernel s i).real {y} = ∏ j, K (replayChunk s i j) (y j) := by
  rw [measureReal_def, pairwiseLookaheadSideRow, Measure.pi_singleton, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ => hK.toKernel_real_singleton _ _

/-- Block success is bounded by the probability of few MAP prediction mistakes,
the predictable-count deviation bound, and survival at an accumulated overlap
hazard. The latter uses the worst supported one-letter row overlap floor. -/
theorem pairwise_finite_replay_bound {X Y M : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure X) [IsProbabilityMeasure P] {K : X → Y → ℝ} (hK : IsRowStochastic K)
    {β : ℝ} (hβ : 0 ≤ β)
    (uniform : ∀ a b, 0 < P.real {a} → 0 < P.real {b} → β ≤ massOverlap (K a) (K b))
    {n early d : ℕ} {k : ℕ} (hk : 0 < k)
    (enc : (Fin n → X) → M) (dec : FiniteSideInformationDecoder n d M X Y)
    {e : ℝ}
    (few : ∀ predict : M → (i : Fin (n/(early+d))) →
      Prefix (fun _ : Fin (n/(early+d)) => (Fin early → X) × (Fin d → X)) i → (Fin early → X),
      (tapeLaw P n).real {s | blockPrefixMistakes predict (enc s)
        (replayChunkSplit n early d X s).1 < k} ≤ e) :
    finiteSideInformationBlockSuccess P hK enc dec ≤
      e + ((n/(early+d) : ℕ) : ℝ) / ((k : ℝ)/2)^2 + Real.exp (-(β^(early+d) * k / 2)) := by
  classical
  let L := early + d
  let m := n / L
  let S := Fin n → X
  let YB := Fin L → Y
  let T := Fin m → YB
  let A := Fin early → X
  let B := A × (Fin d → X)
  let Ω := S × T
  let _ : Nonempty X := nonempty_of_isProbabilityMeasure P
  let _ : Nonempty Y := nonempty_of_isProbabilityMeasure (hK.toKernel (Classical.choice inferInstance))
  let μ : Measure Ω := pairwiseLookaheadGroupedLaw P hK.toKernel n L
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_pairwiseLookaheadGroupedMap n L).aemeasurable).2 inferInstance
  let p (u : Ω) := μ.real {u}
  let blocks (s : S) := (replayChunkSplit n early d X s).1
  let target (i : Fin m) (s : S) : A := (blocks s i).1
  let src (s : S) := (tapeLaw P n).real {s}
  let row (s : S) (i : Fin m) := pairwiseLookaheadSideRow hK.toKernel s i
  let pastB (j : ℕ) (i : Fin m) := i.val < j
  let Obs (j : ℕ) := M × ((i : Fin m) → pastB j i → B) × ((i : Fin m) → pastB j i → YB)
  let observe (j : ℕ) (u : Ω) : Obs j := (enc u.1, fun b _ => blocks u.1 b, fun b _ => u.2 b)
  let selected (i : Fin m) (msg : M) (past : Prefix (fun _ : Fin m => B) i) (s : S) : Prop :=
    enc s = msg ∧ restrict (blocks s) i = past
  let raw (i : Fin m) (msg : M) (past : Prefix (fun _ : Fin m => B) i) (s : S) :=
    if selected i msg past s then src s else 0
  let total i msg past := ∑ s, raw i msg past s
  let posterior i msg past (s : S) := raw i msg past s / total i msg past
  let predict (msg : M) (i : Fin m) (past : Prefix (fun _ : Fin m => B) i) : A :=
    chooseMax (pushMass (target i) (posterior i msg past))
  let mistake (i : Fin m) (u : Ω) : Prop :=
    predict (enc u.1) i (restrict (blocks u.1) i) ≠ target i u.1
  let risk (i : Fin m) (u : Ω) : ℝ :=
    1 - pushMass (target i) (posterior i (enc u.1) (restrict (blocks u.1) i))
      (predict (enc u.1) i (restrict (blocks u.1) i))
  let pass (i : Fin m) (u : Ω) : Prop :=
    replayEarlyDecode dec (enc u.1) i (restrict u.2 i) (u.2 i) = target i u.1
  have hist_iff (j : ℕ) (u v : Ω) :
      observe j v = observe j u ↔ enc v.1 = enc u.1 ∧
        (∀ b : Fin m, b.val < j → blocks v.1 b = blocks u.1 b) ∧
        (∀ b : Fin m, b.val < j → v.2 b = u.2 b) := by
    constructor
    · intro h
      exact ⟨congrArg Prod.fst h,
        fun b hb => congrFun (congrFun (congrArg (fun o => o.2.1) h) b) hb,
        fun b hb => congrFun (congrFun (congrArg (fun o => o.2.2) h) b) hb⟩
    · rintro ⟨he, hs, ht⟩
      exact Prod.ext he (Prod.ext (funext fun b => funext (hs b)) (funext fun b => funext (ht b)))
  have hrefine {i j : ℕ} {u v : Ω} (h : i ≤ j) (eq : observe j u = observe j v) :
      observe i u = observe i v := by
    obtain ⟨he, hs, ht⟩ := (hist_iff j v u).1 eq
    exact (hist_iff i v u).2 ⟨he, fun b hb => hs b (hb.trans_le h), fun b hb => ht b (hb.trans_le h)⟩
  have hist_now {i : Fin m} {u v : Ω} (h : observe i.val u = observe i.val v) :
      enc u.1 = enc v.1 ∧ restrict (blocks u.1) i = restrict (blocks v.1) i ∧
        restrict u.2 i = restrict v.2 i := by
    obtain ⟨he, hs, ht⟩ := (hist_iff i.val v u).1 h
    exact ⟨he, funext fun b => funext (hs b), funext fun b => funext (ht b)⟩
  have adapted_mistake (i : Fin m) (u v : Ω) (h : observe (i.val+1) u = observe (i.val+1) v) :
      mistake i u ↔ mistake i v := by
    obtain ⟨he, hs, _⟩ := hist_now (hrefine (Nat.le_succ _) h)
    have hb := ((hist_iff (i.val+1) v u).1 h).2.1 i (Nat.lt_succ_self _)
    simp only [mistake, he, hs, target, hb]
  have adapted_pass (i : Fin m) (u v : Ω) (h : observe (i.val+1) u = observe (i.val+1) v) :
      pass i u ↔ pass i v := by
    obtain ⟨he, _, ht⟩ := hist_now (hrefine (Nat.le_succ _) h)
    obtain ⟨_, hs, hv⟩ := (hist_iff (i.val+1) v u).1 h
    simp only [pass, he, ht, hv i (Nat.lt_succ_self _), target, hs i (Nat.lt_succ_self _)]
  have predictable (i : Fin m) (u v : Ω) (h : observe i.val u = observe i.val v) : risk i u = risk i v := by
    obtain ⟨he, hs, _⟩ := hist_now h
    simp only [risk, he, hs]
  have raw_nonneg (i : Fin m) (msg : M) (past : Prefix (fun _ : Fin m => B) i) (s : S) :
      0 ≤ raw i msg past s := by
    unfold raw
    split
    · exact measureReal_nonneg
    · exact le_rfl
  have total_nonneg (i : Fin m) (msg : M) (past : Prefix (fun _ : Fin m => B) i) :
      0 ≤ total i msg past := sum_nonneg fun s _ => raw_nonneg i msg past s
  have norm (i : Fin m) (msg : M) (past : Prefix (fun _ : Fin m => B) i)
      (h : 0 < total i msg past) : IsProbVec (posterior i msg past) :=
    ⟨fun s => div_nonneg (raw_nonneg i msg past s) h.le, by
      simp only [posterior, ← Finset.sum_div]
      exact div_self h.ne'⟩
  have risk_range (i : Fin m) (u : Ω) : risk i u ∈ Set.Icc (0 : ℝ) 1 := by
    let msg := enc u.1
    let past := restrict (blocks u.1) i
    rcases (total_nonneg i msg past).eq_or_lt with hz | hp
    · simp [risk, posterior, ← hz, msg, past, pushMass]
    · have hw := norm i msg past hp
      have hq : IsProbVec (pushMass (target i) (posterior i msg past)) :=
        ⟨pushMass_nonneg _ hw.nonneg, (pushMass_sum _ _).trans hw.sum_eq_one⟩
      exact ⟨sub_nonneg.mpr (hq.le_one _), sub_le_self _ (hq.nonneg _)⟩
  have fiber (i : Fin m) (u : Ω) (test : S → YB → Prop) :
      eventMass p {v | observe i.val v = observe i.val u ∧ test v.1 (v.2 i)} =
      (∏ b : {b : Fin m // b < i}, (row u.1 b.1).real {u.2 b.1}) *
        ∑ s, raw i (enc u.1) (restrict (blocks u.1) i) s *
          (row s i).real {y | test s y} := by
    rw [mass_atoms_eq, real_mass_partition_source μ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : selected i (enc u.1) (restrict (blocks u.1) i) s
    · have event :
          {t : T | ((s,t) : Ω) ∈ {v | observe i.val v = observe i.val u ∧ test v.1 (v.2 i)}} =
          {t | (∀ b (h : b < i), t b = restrict u.2 i b h) ∧ t i ∈ {y | test s y}} := by
        obtain ⟨he, hb⟩ := hs
        ext t
        change (observe i.val (s,t) = observe i.val u ∧ test s (t i)) ↔
          (∀ b : Fin m, b < i → t b = u.2 b) ∧ test s (t i)
        rw [hist_iff]
        constructor
        · rintro ⟨⟨_, _, ht⟩, good⟩
          exact ⟨ht, good⟩
        · rintro ⟨ht, good⟩
          exact ⟨⟨he, fun b hb' => congrFun (congrFun hb b) hb', ht⟩, good⟩
      rw [event, pairwiseLookaheadGroupedLaw_fiber_real, pairwiseLookaheadSide_past_current_real]
      have halo : ∀ b : {b : Fin m // b < i}, row s b.1 = row u.1 b.1 := by
        intro b
        have hchunk := replayChunk_eq_of_split_eq s u.1 b.1 (congrFun (congrFun hs.2 b.1) b.2)
        simp only [row, pairwiseLookaheadSideRow, hchunk]
      change src s * ((∏ b : {b : Fin m // b < i}, (row s b.1).real {u.2 b.1}) *
        (row s i).real {y | test s y}) = _
      have eq : (∏ b : {b : Fin m // b < i}, (row s b.1).real {u.2 b.1}) =
          ∏ b : {b : Fin m // b < i}, (row u.1 b.1).real {u.2 b.1} :=
        Finset.prod_congr rfl fun b _ => congrArg (fun ν : Measure YB => ν.real {u.2 b.1}) (halo b)
      rw [eq]
      simp only [raw, ite_eq_left hs]
      ring
    · have event :
          {t : T | ((s,t) : Ω) ∈ {v | observe i.val v = observe i.val u ∧ test v.1 (v.2 i)}} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ⟨ho, _⟩
        obtain ⟨he, hb, _⟩ := (hist_iff i.val u (s,t)).1 ho
        exact hs ⟨he, funext fun b => funext (hb b)⟩
      rw [event]
      simp [raw, hs]
  have fullFiber (i : Fin m) (u : Ω) :
      eventMass p {v | observe i.val v = observe i.val u} =
      (∏ b : {b : Fin m // b < i}, (row u.1 b.1).real {u.2 b.1}) *
        total i (enc u.1) (restrict (blocks u.1) i) := by
    simpa [total] using fiber i u (fun _ _ => True)
  have weighted (i : Fin m) (u : Ω) (test : S → YB → Prop) :
      eventMass p {v | observe i.val v = observe i.val u ∧ test v.1 (v.2 i)} =
      eventMass p {v | observe i.val v = observe i.val u} *
        ∑ s, posterior i (enc u.1) (restrict (blocks u.1) i) s *
          (row s i).real {y | test s y} := by
    let q := total i (enc u.1) (restrict (blocks u.1) i)
    rw [fiber, fullFiber, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hm : raw i (enc u.1) (restrict (blocks u.1) i) s ≤ q :=
      single_le_sum (fun t _ => raw_nonneg i _ _ t) (mem_univ s)
    by_cases hz : q = 0
    · have hr := le_antisymm (hm.trans_eq hz) (raw_nonneg i _ _ s)
      simp [hr, hz, q, posterior]
    · rw [← mul_assoc]
      change _ = q * (raw i _ _ s / q) * _
      rw [mul_div_cancel₀ _ hz]
  have cond (i : Fin m) (u : Ω) :
      risk i u * eventMass p {v | observe i.val v = observe i.val u} =
        eventMass p {v | observe i.val v = observe i.val u ∧ mistake i v} := by
    let msg := enc u.1
    let past := restrict (blocks u.1) i
    let z := predict msg i past
    have same : {v | observe i.val v = observe i.val u ∧ mistake i v} =
        {v | observe i.val v = observe i.val u ∧ z ≠ target i v.1} := by
      ext v
      constructor <;> rintro ⟨hv, hm⟩
      all_goals
        obtain ⟨he, hs, _⟩ := hist_now hv
        exact ⟨hv, by simpa [mistake, z, msg, past, he, hs] using hm⟩
    rw [same, weighted i u (fun s _ => z ≠ target i s)]
    rcases (total_nonneg i msg past).eq_or_lt with hz | hp
    · rw [fullFiber]
      simp [msg, past, ← hz]
    · let w := posterior i msg past
      have hw := norm i msg past hp
      have hmass : (∑ s, w s * (row s i).real {y | z ≠ target i s}) =
          1 - pushMass (target i) w z := by
        classical
        have hrow (s : S) : (row s i).real {y | z ≠ target i s} =
            if target i s = z then 0 else 1 := by
          by_cases h : target i s = z
          · simp [h]
          · simp [h, Ne.symm h]
        calc
          _ = (∑ s, w s) - pushMass (target i) w z := by
            simp only [hrow]
            rw [pushMass, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases h : target i s = z <;> simp [h]
          _ = _ := by rw [hw.sum_eq_one]
      rw [hmass]
      exact mul_comm _ _
  have hazard (i : Fin m) (u : Ω) :
      eventMass p {v | observe i.val v = observe i.val u ∧ pass i v} ≤
        (1 - β^L * risk i u) * eventMass p {v | observe i.val v = observe i.val u} := by
    let msg := enc u.1
    let past := restrict (blocks u.1) i
    let decoder := replayEarlyDecode dec msg i (restrict u.2 i)
    let w := posterior i msg past
    have same : {v | observe i.val v = observe i.val u ∧ pass i v} =
        {v | observe i.val v = observe i.val u ∧ decoder (v.2 i) = target i v.1} := by
      ext v
      constructor <;> rintro ⟨hv, hg⟩
      all_goals
        obtain ⟨he, _, ht⟩ := hist_now hv
        exact ⟨hv, by simpa [pass, decoder, msg, he, ht] using hg⟩
    rw [same, weighted i u (fun s y => decoder y = target i s)]
    rcases (total_nonneg i msg past).eq_or_lt with hz | hp
    · rw [fullFiber]
      simp [msg, past, ← hz]
    · have hw : IsProbVec w := norm i msg past hp
      let Kb (s : S) (y : YB) := (row s i).real {y}
      have supported (s : S) (hs : 0 < w s) : 0 < src s := by
        have hr : 0 < raw i msg past s := by simpa using (lt_div_iff₀ hp).1 hs
        unfold raw at hr
        split at hr
        · exact hr
        · linarith
      have ol (s t : S) (hs : 0 < w s) (ht : 0 < w t) (_ : target i s ≠ target i t) :
          β ^ L ≤ massOverlap (Kb s) (Kb t) := by
        have hs' := supported s hs
        have ht' := supported t ht
        have eq (x : S) : Kb x = fun y => ∏ j, K (replayChunk x i j) (y j) :=
          funext (pairwiseSideRow_atom hK x i)
        rw [eq s, eq t]
        exact supported_replay_chunk_overlap P hK hβ uniform i s t hs' ht'
      have lo := overlap_le_mean_decoding_error hw (K := Kb) (fun s _ => isProbVec_measureReal (row s i))
        (target i) decoder ol
      have hm : Finset.univ.sup' Finset.univ_nonempty (pushMass (target i) w) =
          pushMass (target i) w (predict msg i past) :=
        le_antisymm (Finset.sup'_le _ _ fun a _ => chooseMax_max _ a)
          (Finset.le_sup' _ (Finset.mem_univ _))
      rw [hm] at lo
      have hcomp (s : S) :
          eventMass (Kb s) {y | decoder y ≠ target i s} =
            1 - (row s i).real {y | decoder y = target i s} := by
        rw [mass_atoms_eq]
        exact (measureReal_compl (Set.toFinite {y | decoder y = target i s}).measurableSet).trans
          (by rw [probReal_univ])
      have error_sum : (∑ s, w s * eventMass (Kb s) {y | decoder y ≠ target i s}) =
          1 - ∑ s, w s * (row s i).real {y | decoder y = target i s} := by
        simp only [hcomp, mul_sub, mul_one, Finset.sum_sub_distrib, hw.sum_eq_one]
      rw [error_sum] at lo
      change β ^ L * risk i u ≤ _ at lo
      have hle : ∑ s, w s * (row s i).real {y | decoder y = target i s} ≤ 1 - β^L * risk i u := by
        linarith
      rw [mul_comm (1 - _)]
      exact mul_le_mul_of_nonneg_left hle (eventMass_nonneg (fun _ => measureReal_nonneg) _)
  have combined := blockwise_pass_probability_le p (isProbVec_measureReal μ) observe hrefine
    mistake pass risk adapted_mistake adapted_pass predictable risk_range cond
    (c := β ^ L) (t := (k : ℝ)) (pow_nonneg hβ _) (by exact_mod_cast hk) hazard
  have success : finiteSideInformationBlockSuccess P hK enc dec ≤ eventMass p {u | ∀ i, pass i u} := by
    rw [mass_atoms_eq]
    unfold finiteSideInformationBlockSuccess
    rw [show μ = (tapeLaw (P ⊗ₘ hK.toKernel) n).map (pairwiseLookaheadGroupedMap n L) from rfl,
      map_measureReal_apply (measurable_of_finite _) (Set.toFinite _).measurableSet]
    apply measureReal_mono _ (measure_ne_top _ _)
    intro z hz b
    funext i
    exact (replayEarlyDecode_eq dec (enc (fun j => (z j).1)) b (fun j => (z j).2) i).trans (hz _)
  have few' : eventMass p {u | ((Finset.univ.filter fun i => mistake i u).card : ℝ) < k} ≤ e := by
    rw [mass_atoms_eq]
    let E : Set S := {s | blockPrefixMistakes predict (enc s) (blocks s) < k}
    have ev : {u : Ω | ((Finset.univ.filter fun i => mistake i u).card : ℝ) < k} =
        Prod.fst ⁻¹' E := by
      ext u
      change ((Finset.univ.filter fun i => mistake i u).card : ℝ) < k ↔
        blockPrefixMistakes predict (enc u.1) (blocks u.1) < k
      simp [blockPrefixMistakes, mistake, target]
    rw [ev, ← map_measureReal_apply measurable_fst (Set.toFinite E).measurableSet,
      show μ.map Prod.fst = tapeLaw P n from pairwiseLookaheadGroupedLaw_source P hK.toKernel n L]
    exact few predict
  calc
    _ ≤ _ := success
    _ ≤ _ := combined
    _ ≤ _ := by
      rw [mul_div_assoc]
      refine add_le_add (add_le_add ?_ le_rfl) le_rfl
      convert few' using 4
      refine Iff.of_eq (congrArg (fun s : Finset (Fin m) => (s.card : ℝ) < k) ?_)
      apply Finset.ext
      intro i
      simp only [Finset.mem_filter]

end SublogLookahead.Systems.Logging
