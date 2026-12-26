module

public import SublogLookahead.InformationTheory.SourceCoding.SideInfoFixedLength
public import Mathlib.Data.Fintype.BigOperators
public import SublogLookahead.Foundations.Probability.Vector
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Random binning with side information

The encoder uses the answer alone. When every side-information fiber has at
most K typical answers, its collision contribution is at most K/M for M bins.
The hash counting argument (restriction to all coordinates except one) follows
the Apache-2.0 proof of `binning_collision_prob` in FujiHaruka/information-theory,
`InformationTheory/Shannon/SlepianWolf/Binning.lean`, commit
`46d276387a1312859d3d5e25ce609305c9e21b9f`. Here the proof uses only
mathlib's finite function counts. -/

namespace SublogLookahead.InformationTheory.SourceCoding
open SublogLookahead.Foundations.Probability (eventMass eventMass_def IsProbVec)

open scoped BigOperators
noncomputable section
variable {X Z M : Type*} [Fintype X] [Fintype Z] [Fintype M]
variable [Nonempty Z] [Nonempty M]

private def dropCoordinate [DecidableEq Z] (a b : Z) (h : a ≠ b) :
    {f : Z → M // f a = f b} ≃ ({z : Z // z ≠ b} → M) where
  toFun f i := f.val i.val
  invFun g := ⟨fun z => if hz : z = b then g ⟨a,h⟩ else g ⟨z,hz⟩, by simp [h]⟩
  left_inv f := by
    ext z
    by_cases hz : z = b <;> simp [hz, f.property]
  right_inv g := by funext z; simp [z.property]

/-- Every pair of distinct words collides in a 1/|M| proportion of all
possible encoders. This also applies to one-element message alphabets. -/
theorem collision_count [DecidableEq Z] (a b : Z) (h : a ≠ b) [DecidableEq M] :
    (∑ f : Z → M, if f a = f b then (1:ℝ) else 0) =
       (Fintype.card (Z → M) : ℝ) / Fintype.card M := by
  classical
  have card_eq := Fintype.card_congr (dropCoordinate (M:=M) a b h)
  have hf : Fintype.card {z : Z // z ≠ b} = Fintype.card Z - 1 := by
    rw [Fintype.card_subtype_compl]; simp
  have hz := Fintype.card_pos (α := Z)
  have hm : (Fintype.card M : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Fintype.card_subtype, card_eq, Fintype.card_fun, Fintype.card_fun, hf]
  push_cast
  apply (eq_div_iff hm).mpr
  rw [← pow_succ, Nat.sub_add_cancel hz]

/-- The decoder picks a typical answer having the supplied message whenever
one exists. It can be wrong on a typical word only in the presence of an alias. -/
def typicalDecoder (T : X → Finset Z) (f : Z → M) (x : X) (m : M) : Z := by
  classical
  exact if h : ∃ z ∈ T x, f z = m then h.choose else Classical.arbitrary _

omit [Fintype X] [Fintype Z] [Fintype M] [Nonempty M] in
private theorem alias_of_error [DecidableEq Z] (T : X → Finset Z) (f : Z → M) (x : X) (z : Z)
    (ht : z ∈ T x) (he : typicalDecoder T f x (f z) ≠ z) :
    ∃ z' ∈ (T x).erase z, f z' = f z := by
  classical
  have h : ∃ z' ∈ T x, f z' = f z := ⟨z, ht, rfl⟩
  obtain ⟨hi,hbin⟩ := h.choose_spec
  have ne : h.choose ≠ z := by simpa [typicalDecoder,h] using he
  exact ⟨_, Finset.mem_erase.mpr ⟨ne,hi⟩, hbin⟩


omit [Fintype X] [Fintype Z] [Fintype M] [Nonempty M] in
/-- **Binning, averaged over the hash family.** Let every pair of distinct words `a ≠ b`
collide under at most a `c a b` fraction of the hashes. For any finite source and candidate sets
`T x`, the decoding error of `typicalDecoder T f`, summed over the family, is at most `|F|` times
the mass outside the candidate sets plus `K`, where `K ≥ 0` bounds `∑_{a ∈ T x, a ≠ z} c a z` for
every `z ∈ T x`. -/
theorem sum_eventMass_hash_binning_le [DecidableEq Z] [DecidableEq M] {F : Type*} [Fintype F]
    (hash : F → Z → M) (c : Z → Z → ℝ)
    (collision : ∀ a b, a ≠ b →
      (∑ f, if hash f a = hash f b then (1 : ℝ) else 0) ≤ Fintype.card F * c a b)
    {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : IsProbVec w)
    (side : Ω → X) (answer : Ω → Z) (T : X → Finset Z) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ x, ∀ z ∈ T x, ∑ a ∈ (T x).erase z, c a z ≤ K) :
    ∑ f : F, eventMass w {u | typicalDecoder T (hash f) (side u) (hash f (answer u)) ≠ answer u} ≤
      Fintype.card F * (eventMass w {u | answer u ∉ T (side u)} + K) := by
  classical
  let N : ℝ := Fintype.card F
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let err (f : F) (u : Ω) : ℝ :=
    if typicalDecoder T (hash f) (side u) (hash f (answer u)) ≠ answer u then 1 else 0
  let fail (f : F) :=
    eventMass w {u | typicalDecoder T (hash f) (side u) (hash f (answer u)) ≠ answer u}
  let outside := eventMass w {u | answer u ∉ T (side u)}
  have per (u : Ω) : ∑ f, err f u ≤ N * ((if answer u ∈ T (side u) then 0 else 1) + K) := by
    by_cases ht : answer u ∈ T (side u)
    · rw [ite_eq_left ht, zero_add]
      have point (f : F) : err f u ≤ ∑ a ∈ (T (side u)).erase (answer u),
          if hash f a = hash f (answer u) then (1 : ℝ) else 0 := by
        by_cases he : typicalDecoder T (hash f) (side u) (hash f (answer u)) ≠ answer u
        · obtain ⟨a, ha, hf⟩ := alias_of_error T (hash f) (side u) (answer u) ht he
          simp only [err, ite_eq_left he]
          simpa [hf] using Finset.single_le_sum
            (f := fun a => if hash f a = hash f (answer u) then (1 : ℝ) else 0)
            (fun a _ => by split <;> norm_num) ha
        · simp only [err, ite_eq_right he]
          exact Finset.sum_nonneg fun a _ => by split <;> norm_num
      calc ∑ f, err f u ≤ ∑ f, ∑ a ∈ (T (side u)).erase (answer u),
              (if hash f a = hash f (answer u) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun f _ => point f
        _ = ∑ a ∈ (T (side u)).erase (answer u), ∑ f,
              (if hash f a = hash f (answer u) then (1 : ℝ) else 0) := Finset.sum_comm
        _ ≤ ∑ a ∈ (T (side u)).erase (answer u), N * c a (answer u) :=
            Finset.sum_le_sum fun a ha => collision a (answer u) (Finset.mem_erase.mp ha).1
        _ = N * ∑ a ∈ (T (side u)).erase (answer u), c a (answer u) := (Finset.mul_sum ..).symm
        _ ≤ N * K := mul_le_mul_of_nonneg_left (hK _ _ ht) hN
    · rw [ite_eq_right ht]
      calc ∑ f, err f u ≤ ∑ _f : F, (1 : ℝ) :=
            Finset.sum_le_sum fun f _ => by simp only [err]; split <;> norm_num
        _ = N := by simp [N]
        _ ≤ N * (1 + K) := by nlinarith
  have hfail (f : F) : fail f = ∑ u, w u * err f u := by
    simp [fail, err, eventMass_def, mul_ite]
  have hout : (∑ u, w u * (if answer u ∈ T (side u) then (0 : ℝ) else 1)) = outside := by
    simp [outside, eventMass_def, mul_ite, ite_not]
  change (∑ f, fail f) ≤ N * (outside + K)
  simp only [hfail]
  rw [Finset.sum_comm]
  calc
    _ = ∑ u, w u * (∑ f, err f u) := by simp only [Finset.mul_sum]
    _ ≤ ∑ u, w u * (N * ((if answer u ∈ T (side u) then 0 else 1) + K)) :=
      Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (per u) (hw.nonneg u)
    _ = _ := by
      simp_rw [mul_left_comm (w _) N, mul_add]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hout,
        ← Finset.sum_mul, hw.sum_eq_one, one_mul]

omit [Fintype X] [Fintype Z] [Fintype M] [Nonempty M] in
/-- Binning with a finite hash family. Let every pair of distinct words `a ≠ b` collide under
at most a `c a b` fraction of the hashes. For any finite source and candidate sets `T x`, some
hash `f` in the family, decoded by `typicalDecoder T f`, errs with probability at most the mass
outside the candidate sets plus `K`, where `K ≥ 0` bounds `∑_{a ∈ T x, a ≠ z} c a z` for every
`z ∈ T x`. The proof averages the error over the family (`sum_eventMass_hash_binning_le`).
Universal hashing (`c = 1 / |M|`) gives `binning_achievability`, `binary_syndrome_binning` and
`two_encoder_binning`. -/
theorem exists_hash_binning [DecidableEq Z] [DecidableEq M] {F : Type*} [Fintype F] [Nonempty F]
    (hash : F → Z → M) (c : Z → Z → ℝ)
    (collision : ∀ a b, a ≠ b →
      (∑ f, if hash f a = hash f b then (1 : ℝ) else 0) ≤ Fintype.card F * c a b)
    {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : IsProbVec w)
    (side : Ω → X) (answer : Ω → Z) (T : X → Finset Z) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ x, ∀ z ∈ T x, ∑ a ∈ (T x).erase z, c a z ≤ K) :
    ∃ f : F, eventMass w {u | typicalDecoder T (hash f) (side u) (hash f (answer u)) ≠ answer u} ≤
      eventMass w {u | answer u ∉ T (side u)} + K := by
  classical
  let N : ℝ := Fintype.card F
  let fail (f : F) :=
    eventMass w {u | typicalDecoder T (hash f) (side u) (hash f (answer u)) ≠ answer u}
  let outside := eventMass w {u | answer u ∉ T (side u)}
  have avg : (∑ f, fail f) ≤ N * (outside + K) :=
    sum_eventMass_hash_binning_le hash c collision w hw side answer T K hK0 hK
  by_contra! h
  have strict := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset F))
    Finset.univ_nonempty (fun f _ => h f)
  exact not_lt_of_ge avg (by
    simpa only [N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add] using strict)

omit [Fintype X] in
/-- A fixed encoder observing the answer alone attains the random-binning
error bound for arbitrary finite source weights, including zero-probability atoms. -/
theorem binning_achievability {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : IsProbVec w)
    (side : Ω → X) (answer : Ω → Z) (T : X → Finset Z)
    (K : ℝ) (hK : ∀ x, ((T x).card : ℝ) ≤ K) :
    ∃ enc : Z → M, ∃ dec : X → M → Z,
      eventMass w {u | dec (side u) (enc (answer u)) ≠ answer u} ≤
        eventMass w {u | answer u ∉ T (side u)} + K / Fintype.card M := by
  classical
  have : Nonempty Ω := hw.nonempty
  have hK0 : 0 ≤ K := (Nat.cast_nonneg _).trans (hK (side (Classical.arbitrary Ω)))
  obtain ⟨f, hf⟩ := exists_hash_binning (F := Z → M) (fun f => f) (fun _ _ => 1 / Fintype.card M)
    (fun a b hab => (collision_count a b hab).le.trans_eq (div_eq_mul_one_div _ _)) w hw side
    answer T (K / Fintype.card M) (div_nonneg hK0 (Nat.cast_nonneg _)) fun x z _ => by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      exact div_le_div_of_nonneg_right
        ((by exact_mod_cast Finset.card_erase_le : (((T x).erase z).card : ℝ) ≤ (T x).card).trans
          (hK x)) (Nat.cast_nonneg _)
  exact ⟨f, typicalDecoder T f, hf⟩

end
end SublogLookahead.InformationTheory.SourceCoding
