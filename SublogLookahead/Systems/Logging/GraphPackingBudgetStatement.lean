module

public import SublogLookahead.Foundations.Divergence.Entropy
public import SublogLookahead.Foundations.Divergence.KL
public import SublogLookahead.Foundations.Probability.MassOverlapStatement
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

namespace SublogLookahead.Systems.Logging

open Foundations.Divergence Foundations.Probability
open scoped Classical

noncomputable section

universe o m v z y u

local notation "observedMass" => @pushMass _ _ _ (Classical.decEq _)

/-- A finite word decoded under a success-conditioned law obeys one entropy bound accounting
for its message, its residual tail, the late symbols in each block, typical graph packing,
and a shared interleaved relative-entropy budget. The reference may have zero atom masses. -/
def GraphPackingWordBudget : Prop :=
  ∀ {Ω : Type o} {M : Type m} {V : Type v} {Z : Type z} {Y : Type y} {U : Type u} [Fintype Ω] [Fintype M] [Fintype V] [Fintype Z] [Fintype Y]
    [Fintype U] [Nonempty M] [Nonempty V] [Nonempty Z] [Nonempty U],
  ∀ (n : ℕ) (message : Ω → M) (source : Ω → Fin n → V × Z) (side : Ω → Fin n → Y)
    (tail : Ω → U) (Q P : Ω → ℝ), IsProbVec Q → IsProbVec P →
  ∀ {σ : ℝ}, 0 < σ → (∀ ω, σ * Q ω ≤ P ω) →
  ∀ (sourceRow : (b : Fin n) → M × (Fin b.val → V × Z) → V × Z → ℝ)
    (K : V × Z → Y → ℝ), (∀ b, IsRowStochastic (sourceRow b)) → IsRowStochastic K →
    let core (b : Fin n) (ω : Ω) := (message ω, fun j : Fin b.val => source ω (j.castLE b.isLt.le))
    let hist (b : Fin n) (ω : Ω) := (core b ω, fun j : Fin b.val => side ω (j.castLE b.isLt.le))
    let present (b : Fin n) (ω : Ω) := (hist b ω, source ω b)
    (∀ b h x, observedMass (present b) P (h,x) =
      observedMass (hist b) P h * sourceRow b h.1 x) →
    (∀ b c y, observedMass (fun ω => (present b ω, side ω b)) P (c,y) =
      observedMass (present b) P c * K c.2 y) →
    ∀ (decode : (b : Fin n) → (M × (Fin b.val → V × Z)) × (Fin b.val → Y) → V → Y → Z),
    (∀ b ω, 0 < Q ω → decode b (hist b ω) (source ω b).1 (side ω b) = (source ω b).2) →
    ∀ (G : SimpleGraph Z) (T : Set Z) {A : ℕ}, 1 ≤ A →
    (∀ s : Finset Z, (s : Set Z) ⊆ T → G.IsIndepSet (s : Set Z) → s.card ≤ A) →
    ∀ {ρ a : ℝ}, 0 < ρ →
    (∀ b h v z t, 0 < observedMass (present b) Q (h,(v,z)) →
      0 < observedMass (present b) Q (h,(v,t)) →
      G.Adj z t → ρ ≤ massOverlap (K (v,z)) (K (v,t))) →
    (∀ b, eventMass P {ω | (source ω b).2 ∉ T} ≤ a) →
    entropy (observedMass (fun ω => (source ω, tail ω)) Q) ≤
      Real.log (Fintype.card M) + Real.log (Fintype.card U) +
      n * (Real.log (Fintype.card V) + Real.log 2 + Real.log A) +
      Real.log (Fintype.card Z) * (n * a / σ) +
      max 1 (2 * Real.log (Fintype.card Z) / ρ) * kl Q P

end
end SublogLookahead.Systems.Logging
