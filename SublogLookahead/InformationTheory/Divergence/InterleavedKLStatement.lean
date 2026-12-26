module

public import SublogLookahead.Foundations.Divergence.Entropy
public import SublogLookahead.Foundations.Divergence.KL
public import SublogLookahead.Foundations.Probability.Coupling
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-! # Interleaved relative-entropy budget for finite observations -/

namespace SublogLookahead.InformationTheory.Divergence

open Foundations.Divergence Foundations.Probability
open scoped Classical

universe u v w z

noncomputable section

/-- The true source prefix and the whole-word message known before a block. -/
def blockSourceHistory {Ω M X : Type*} {n : ℕ}
    (message : Ω → M) (source : Ω → Fin n → X) (b : ℕ) (hb : b ≤ n) (ω : Ω) :
    M × (Fin b → X) :=
  (message ω, fun j => source ω (j.castLE hb))

/-- The source history together with the side-information prefix before a block. -/
def blockHistory {Ω M X Y : Type*} {n : ℕ}
    (message : Ω → M) (source : Ω → Fin n → X) (side : Ω → Fin n → Y)
    (b : ℕ) (hb : b ≤ n) (ω : Ω) : (M × (Fin b → X)) × (Fin b → Y) :=
  (blockSourceHistory message source b hb ω, fun j => side ω (j.castLE hb))

/-- The mass of an observed value under finite weights on the original
outcomes. The observation alphabet uses classical decidable equality. -/
abbrev observationMass {Ω A : Type*} [Fintype Ω]
    (f : Ω → A) (w : Ω → ℝ) : A → ℝ :=
  @pushMass Ω A _ (Classical.decEq A) f w

/-- A joint table of two finite observations with a common underlying law. -/
abbrev jointObservationMass {Ω A B : Type*} [Fintype Ω]
    (f : Ω → A) (g : Ω → B) (w : Ω → ℝ) (a : A) (b : B) : ℝ :=
  observationMass (fun ω => (f ω, g ω)) w (a, b)

/-- With the message revealed first and each source block revealed before its
side block, the total conditional entropy gained by revealing prior side
blocks and the sum of the current-side row divergences are jointly bounded
by the divergence between the two whole laws. The reference source rows
ignore past side observations and the reference side row depends on the
current source block. The tilted law can have arbitrary dependencies. -/
def InterleavedKLBudget : Prop :=
  ∀ {Ω : Type u} {M : Type v} {X : Type w} {Y : Type z} [Fintype Ω] [Fintype M] [Fintype X] [Fintype Y] (n : ℕ)
    (message : Ω → M) (source : Ω → Fin n → X) (side : Ω → Fin n → Y)
    (Q P : Ω → ℝ), IsProbVec Q → IsProbVec P → (∀ ω, 0 < Q ω → 0 < P ω) →
  ∀ (sourceRow : (b : Fin n) → M × (Fin b.val → X) → X → ℝ)
    (sideRow : X → Y → ℝ),
    (∀ b, IsRowStochastic (sourceRow b)) → IsRowStochastic sideRow →
    let hist (b : Fin n) := blockHistory message source side b.val b.isLt.le
    let core (b : Fin n) := blockSourceHistory message source b.val b.isLt.le
    let present (b : Fin n) := fun ω => (hist b ω, source ω b)
    (∀ b c x, jointObservationMass (hist b) (fun ω => source ω b) P c x =
      observationMass (hist b) P c * sourceRow b c.1 x) →
    (∀ b c y, jointObservationMass (present b) (fun ω => side ω b) P c y =
      observationMass (present b) P c * sideRow c.2 y) →
    (∑ b : Fin n,
      (conditionalEntropy (jointObservationMass (core b) (fun ω => source ω b) Q) -
        conditionalEntropy (jointObservationMass (hist b) (fun ω => source ω b) Q))) +
      (∑ b : Fin n, ∑ c, observationMass (present b) Q c *
        kl (fun y => jointObservationMass (present b) (fun ω => side ω b) Q c y /
          observationMass (present b) Q c) (sideRow c.2)) ≤ kl Q P

end

end SublogLookahead.InformationTheory.Divergence
