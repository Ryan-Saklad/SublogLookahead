module

public import SublogLookahead.InformationTheory.Divergence.InterleavedKL
public import SublogLookahead.InformationTheory.GraphEntropy.SuccessPackingEntropy

@[expose] public section

/-! # Packing the early source observation with its late suffix revealed -/

namespace SublogLookahead.InformationTheory.GraphEntropy

open Foundations.Divergence Foundations.Probability SublogLookahead.InformationTheory.Divergence Finset Real
open scoped Classical

noncomputable section

private theorem observed_pos_witness {Ω A : Type*} [Fintype Ω] (f : Ω → A)
    {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) {a : A} (pos : 0 < observationMass f q a) :
    ∃ ω, 0 < q ω ∧ f ω = a := by
  change 0 < ∑ ω, if f ω = a then q ω else 0 at pos
  obtain ⟨ω, _, live⟩ := (sum_pos_iff_of_nonneg (fun ω _ => by split <;> simp [hq])).mp pos
  split at live
  · exact ⟨ω, live, by assumption⟩
  · exact (lt_irrefl _ live).elim

/-- The bound on conditional entropy uses the original observation law for the atypical
event and the actual posterior side rows for KL. The late and early source coordinates
are grouped together in each KL row, even though only the early coordinate is decoded. -/
theorem observed_success_packing {Ω H V Z Y : Type*}
    [Fintype Ω] [Fintype H] [Fintype V] [Fintype Z] [Fintype Y]
    (history : Ω → H) (source : Ω → V × Z) (side : Ω → Y) {Q : Ω → ℝ}
    (hQ : IsProbVec Q) (K : V × Z → Y → ℝ) (hK : IsRowStochastic K)
    (decode : H → V → Y → Z)
    (ac : ∀ ω, 0 < Q ω → 0 < K (source ω) (side ω))
    (success : ∀ ω, 0 < Q ω → decode (history ω) (source ω).1 (side ω) = (source ω).2)
    (G : SimpleGraph Z) (T : Set Z) {A : ℕ} (hA : 1 ≤ A)
    (pack : ∀ s : Finset Z, (s : Set Z) ⊆ T → G.IsIndepSet (s : Set Z) → s.card ≤ A)
    {ρ : ℝ} (hρ : 0 < ρ)
    (overlap : ∀ h v z t,
      0 < observationMass (fun ω => (history ω, source ω)) Q (h,(v,z)) →
      0 < observationMass (fun ω => (history ω, source ω)) Q (h,(v,t)) →
      G.Adj z t → ρ ≤ massOverlap (K (v,z)) (K (v,t))) :
    let ctx := fun ω => (history ω, (source ω).1)
    let obs := fun ω => (history ω, source ω)
    conditionalEntropy (jointObservationMass ctx (fun ω => (source ω).2) Q) ≤
      log 2 + log A + log (Fintype.card Z) * (eventMass Q {ω | (source ω).2 ∉ T} +
        2 * (∑ a, observationMass obs Q a *
          kl (fun y => jointObservationMass obs side Q a y / observationMass obs Q a) (K a.2)) / ρ) := by
  dsimp only
  let ctx (ω : Ω) := (history ω, (source ω).1)
  let obs (ω : Ω) := (history ω, source ω)
  let m := observationMass ctx Q
  let J := jointObservationMass ctx (fun ω => (source ω).2) Q
  let w (c : H × V) (z : Z) := J c z / m c
  let r := observationMass obs Q
  let R (a : H × (V × Z)) (y : Y) := jointObservationMass obs side Q a y / r a
  have hm : IsProbVec m := ⟨observationMass_nonneg _ hQ.nonneg, (observationMass_sum ..).trans hQ.sum_eq_one⟩
  have jointnn (c : H × V) (z : Z) : 0 ≤ J c z := observationMass_nonneg _ hQ.nonneg _
  have row (c : H × V) : ∑ z, J c z = m c := jointObservationMass_fst ..
  have hw (c : H × V) (hc : 0 < m c) : IsProbVec (w c) :=
    ⟨fun z => div_nonneg (jointnn c z) hc.le, by
      change (∑ z, J c z / m c) = 1
      rw [← sum_div, row, div_self hc.ne']⟩
  have cell (c : H × V) (z : Z) : J c z = r (c.1,(c.2,z)) := by
    rcases c with ⟨h,v⟩
    unfold J r ctx obs jointObservationMass observationMass pushMass
    apply sum_congr rfl
    intro ω _
    rcases e : source ω with ⟨u,t⟩
    simp only [e, Prod.mk.injEq, and_assoc]
  have law (c : H × V) (z : Z) : m c * w c z = J c z := by
    rcases (hm.nonneg c).eq_or_lt with h | h
    · have zero := (sum_eq_zero_iff_of_nonneg (fun t _ => jointnn c t)).mp ((row c).trans h.symm) z (mem_univ z)
      simp [← h, zero]
    · dsimp only [w]
      field_simp
  have rprob (a : H × (V × Z)) (ha : 0 < r a) : IsProbVec (R a) :=
    ⟨fun y => div_nonneg (observationMass_nonneg _ hQ.nonneg _) ha.le, by
      change (∑ y, jointObservationMass obs side Q a y / r a) = 1
      rw [← sum_div, jointObservationMass_fst]
      exact div_self ha.ne'⟩
  have live (c : H × V) (hc : 0 < m c) (z : Z) (hz : 0 < w c z) : 0 < r (c.1,(c.2,z)) := by
    rw [← cell, ← law]
    exact mul_pos hc hz
  have support (a : H × (V × Z)) (y : Y) (hy : 0 < jointObservationMass obs side Q a y) :
      0 < K a.2 y ∧ decode a.1 a.2.1 y = a.2.2 := by
    obtain ⟨ω, hω, eq⟩ := observed_pos_witness (fun ω => (obs ω, side ω)) hQ.nonneg hy
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj eq
    subst y
    subst a
    exact ⟨ac ω hω, success ω hω⟩
  let atyp (c : H × V) := eventMass (w c) Tᶜ
  let cost (c : H × V) := ∑ z, w c z * kl (R (c.1,(c.2,z))) (K (c.2,z))
  have per (c : H × V) (hc : 0 < m c) : entropy (w c) ≤
      log 2 + log A + log (Fintype.card Z) * (atyp c + 2 * cost c / ρ) := by
    apply success_packing_entropy (hw c hc) (K := fun z => K (c.2,z))
      (Q := fun z => R (c.1,(c.2,z))) (fun z _ => hK _) (fun z hz => rprob _ (live c hc z hz))
      G (decode c.1 c.2) T hA pack hρ
    · intro z t hz ht
      exact overlap _ _ z t (live c hc z hz) (live c hc t ht)
    · intro z _ y hy
      apply div_eq_zero_iff.mpr
      left
      by_contra! hn
      have pos := lt_of_le_of_ne (observationMass_nonneg _ hQ.nonneg _) (Ne.symm hn)
      exact (support (c.1,(c.2,z)) y pos).1.ne' hy
    · intro z _ y notdecoded
      apply div_eq_zero_iff.mpr
      left
      by_contra! hn
      have pos := lt_of_le_of_ne (observationMass_nonneg _ hQ.nonneg _) (Ne.symm hn)
      exact notdecoded (support (c.1,(c.2,z)) y pos).2
  have atypSum : ∑ c, m c * atyp c = eventMass Q {ω | (source ω).2 ∉ T} := by
    let test (a : (H × V) × Z) : ℝ := if a.2 ∈ T then 0 else 1
    have integral := pushMass_integral (fun ω => (ctx ω,(source ω).2)) Q test
    rw [← observationMass_eq_pushMass, Fintype.sum_prod_type] at integral
    calc
      _ = ∑ c, ∑ z, J c z * test (c,z) := by
        apply sum_congr rfl
        intro c _
        rw [show atyp c = ∑ z, if z ∈ Tᶜ then w c z else 0 from eventMass_def .., mul_sum]
        apply sum_congr rfl
        intro z _
        by_cases hz : z ∈ T <;> simp [hz,test,law]
      _ = _ := integral.trans (by
        rw [eventMass_def]
        apply sum_congr rfl
        intro ω _
        by_cases h : (source ω).2 ∈ T <;> simp [test,h])
  have costSum : ∑ c, m c * cost c = ∑ a, r a * kl (R a) (K a.2) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [cost, Fintype.sum_prod_type, mul_sum, ← mul_assoc, law, cell]
  have result := conditional_entropy_le_mean_packing hm hw atyp cost
    (log 2 + log A) (log (Fintype.card Z)) ρ per
  simp_rw [law] at result
  rw [atypSum, costSum] at result
  exact result

end
end SublogLookahead.InformationTheory.GraphEntropy
