module

public import SublogLookahead.InformationTheory.GraphEntropy.ObservedSuccessPacking
public import SublogLookahead.Systems.Logging.GraphPackingBudgetStatement

@[expose] public section

/-! # The finite source entropy budget for typical graph packing -/

namespace SublogLookahead.Systems.Logging

open SublogLookahead.InformationTheory.Divergence SublogLookahead.InformationTheory.GraphEntropy
open Foundations.Divergence Foundations.Probability Finset Real
open scoped Classical

noncomputable section

/-- Pointwise domination of a successful law bounds every finite event, including an
atypical early-block event that depends on the full experiment. -/
private theorem eventMass_le_of_scaled_domination {Ω : Type*} [Fintype Ω] {Q P : Ω → ℝ}
    {σ : ℝ} (hσ : 0 < σ) (dom : ∀ ω, σ * Q ω ≤ P ω) (E : Set Ω) :
    eventMass Q E ≤ eventMass P E / σ := by
  rw [le_div_iff₀ hσ, eventMass_def, eventMass_def, sum_mul]
  apply sum_le_sum
  intro ω _
  by_cases h : ω ∈ E <;> simp [h, mul_comm, dom]

private theorem atom_le_observationMass {Ω A : Type*} [Fintype Ω] (f : Ω → A)
    {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (ω : Ω) : P ω ≤ observationMass f P (f ω) := by
  have h := single_le_sum (s := (univ : Finset Ω)) (f := fun t => if f t = f ω then P t else 0)
    (fun t _ => by split <;> simp [hP]) (mem_univ ω)
  simpa [observationMass, pushMass] using h

/-- A single joint budget for information leakage and side-row KL costs the larger of
their two coefficients, even when the leakage and the divergence vary from block to block. -/
private theorem shared_entropy_penalty {u v D k : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (budget : u + v ≤ D) :
    u + k * v ≤ max 1 k * D := by
  calc
    _ ≤ max 1 k * u + max 1 k * v := add_le_add
      (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 k) hu)
      (mul_le_mul_of_nonneg_right (le_max_right 1 k) hv)
    _ = _ := (mul_add ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left budget (zero_le_one.trans (le_max_left ..))

set_option maxHeartbeats 900000 in
theorem graph_packing_word_budget : GraphPackingWordBudget := by
  intro Ω M V Z Y U _ _ _ _ _ _ _ _ _ _ n message source side tail Q P hQ hP σ hσ dom
    sourceRow K hsrc hK
  dsimp only
  intro srcRaw sideRaw decode correct G T A hA pack ρ a hρ adjacentRaw atypical
  let core (b : Fin n) := blockSourceHistory message source b.val b.isLt.le
  let hist (b : Fin n) := blockHistory message source side b.val b.isLt.le
  let obs (b : Fin n) (ω : Ω) := (hist b ω, source ω b)
  let ctx (b : Fin n) (ω : Ω) := (hist b ω, (source ω b).1)
  let H (b : Fin n) := conditionalEntropy (jointObservationMass (ctx b) (fun ω => (source ω b).2) Q)
  let leakage (b : Fin n) :=
    conditionalEntropy (jointObservationMass (core b) (fun ω => source ω b) Q) -
    conditionalEntropy (jointObservationMass (hist b) (fun ω => source ω b) Q)
  let cost (b : Fin n) := ∑ c, observationMass (obs b) Q c *
    kl (fun y => jointObservationMass (obs b) (fun ω => side ω b) Q c y /
      observationMass (obs b) Q c) (K c.2)
  have src (b : Fin n) (h) (x) : jointObservationMass (hist b) (fun ω => source ω b) P h x =
      observationMass (hist b) P h * sourceRow b h.1 x := by
    exact srcRaw b h x
  have row (b : Fin n) (c) (y) : jointObservationMass (obs b) (fun ω => side ω b) P c y =
      observationMass (obs b) P c * K c.2 y := by
    exact sideRaw b c y
  have live (ω : Ω) (h : 0 < Q ω) : 0 < P ω := (mul_pos hσ h).trans_le (dom ω)
  have bud : (∑ b, leakage b) + (∑ b, cost b) ≤ kl Q P :=
    interleavedKLBudget n message source side Q P hQ hP live sourceRow K hsrc hK src row
  have un : 0 ≤ ∑ b, leakage b := by
    refine sum_nonneg fun b (_ : b ∈ univ) => ?_
    apply sub_nonneg.mpr
    let p (ω : Ω) (j : Fin b.val) := side ω (j.castLE b.isLt.le)
    change conditionalEntropy (jointObservationMass (fun ω => (core b ω, p ω)) (fun ω => source ω b) Q) ≤
      conditionalEntropy (jointObservationMass (core b) (fun ω => source ω b) Q)
    exact conditionalEntropy_jointObservation_le_forget (core b) p (fun ω => source ω b) Q hQ.nonneg
  have vn : 0 ≤ ∑ b, cost b := by
    refine sum_nonneg fun b (_ : b ∈ univ) => ?_
    exact kl_jointObservation_rows_nonneg (obs b) (fun ω => side ω b) Q P (fun c => K c.2)
      hQ.nonneg hP.nonneg live (fun c => hK _) (row b)
  let B := log (Fintype.card Z)
  have hB : 0 ≤ B := log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card Z from Fintype.card_pos))
  have block (b : Fin n) : H b ≤ log 2 + log A + B * (a / σ) + (2 * B / ρ) * cost b := by
    have hAC (ω : Ω) (h : 0 < Q ω) : 0 < K (source ω b) (side ω b) := by
      have hcell := (live ω h).trans_le
        (atom_le_observationMass (fun t => (obs b t, side t b)) hP.nonneg ω)
      change 0 < jointObservationMass (obs b) (fun ω => side ω b) P (obs b ω) (side ω b) at hcell
      rw [row] at hcell
      exact pos_of_mul_pos_right hcell (observationMass_nonneg _ hP.nonneg _)
    have adjacent (h) (v) (z t : Z) (h₁ : 0 < observationMass (obs b) Q (h,(v,z)))
        (h₂ : 0 < observationMass (obs b) Q (h,(v,t))) :
        G.Adj z t → ρ ≤ massOverlap (K (v,z)) (K (v,t)) := by
      exact adjacentRaw b h v z t h₁ h₂
    have base := observed_success_packing (hist b) (fun ω => source ω b) (fun ω => side ω b)
      hQ K hK (decode b) hAC (correct b) G T hA pack hρ adjacent
    have small := (eventMass_le_of_scaled_domination hσ dom {ω | (source ω b).2 ∉ T}).trans
      (div_le_div_of_nonneg_right (atypical b) hσ.le)
    change H b ≤ log 2 + log A + B * (eventMass Q {ω | (source ω b).2 ∉ T} + 2 * cost b / ρ) at base
    calc
      _ ≤ _ := base
      _ ≤ log 2 + log A + B * (a / σ + 2 * cost b / ρ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add small le_rfl) hB)
      _ = _ := by ring
  have total := sum_le_sum (fun b (_ : b ∈ univ) => block b)
  rw [sum_add_distrib, ← mul_sum] at total
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  have early := conditionalEntropy_source_le_early_of_leakage message source side Q hQ
    (∑ b, leakage b) le_rfl
  change _ ≤ (∑ b, H b) + _ + (∑ b, leakage b) at early
  have endCost := conditionalEntropy_jointObservation_add_tail_le message source tail Q hQ
  have msg := entropy_pushMass_le_conditional_add_log_message message (fun ω => (source ω,tail ω)) Q hQ
  have shared := shared_entropy_penalty (k := 2*B/ρ) un vn bud
  let fixed := log (Fintype.card M) + log (Fintype.card U) +
    n * (log (Fintype.card V) + log 2 + log A) + B * (n * a / σ)
  change entropy (observationMass (fun ω => (source ω, tail ω)) Q) ≤
    fixed + max 1 (2 * B / ρ) * kl Q P
  have combined : entropy (observationMass (fun ω => (source ω, tail ω)) Q) ≤
      fixed + ((∑ b, leakage b) + (2 * B / ρ) * (∑ b, cost b)) := by
    calc
      _ ≤ conditionalEntropy (jointObservationMass message (fun ω => (source ω, tail ω)) Q) +
          log (Fintype.card M) := msg
      _ ≤ conditionalEntropy (jointObservationMass message source Q) +
          log (Fintype.card U) + log (Fintype.card M) := add_le_add endCost le_rfl
      _ ≤ (((∑ b, H b) + n * log (Fintype.card V) + (∑ b, leakage b)) +
          log (Fintype.card U)) + log (Fintype.card M) :=
        add_le_add (add_le_add early le_rfl) le_rfl
      _ ≤ ((n * (log 2 + log A + B * (a / σ)) + (2 * B / ρ) * (∑ b, cost b) +
          n * log (Fintype.card V) + (∑ b, leakage b)) + log (Fintype.card U)) +
          log (Fintype.card M) :=
        add_le_add (add_le_add (add_le_add (add_le_add total le_rfl) le_rfl) le_rfl) le_rfl
      _ = _ := by dsimp only [fixed]; ring
  exact combined.trans (add_le_add le_rfl shared)

end
end SublogLookahead.Systems.Logging
