module

public import SublogLookahead.Foundations.Divergence.KL
public import SublogLookahead.Foundations.Probability.MassOverlapStatement
public import SublogLookahead.Foundations.Probability.Vector

@[expose] public section

/-! Finite decoding bounds under pairwise common mass. -/

namespace SublogLookahead.InformationTheory.GraphEntropy

open Foundations.Probability Foundations.Divergence

universe u v l

/-- If channel rows for distinct positive-prior targets overlap by at least ζ, the
mean error of every decoder is at least ζ times the prior probability outside a
most likely target. The target may identify several source states. -/
def OverlapDecodingError : Prop :=
  ∀ {S : Type u} {Y : Type v} {Z : Type l} [Fintype S] [Fintype Y] [Fintype Z]
    [DecidableEq Z] [Nonempty Z] {w : S → ℝ} (_hw : IsProbVec w)
    {K : S → Y → ℝ} (_hK : ∀ s, 0 < w s → IsProbVec (K s))
    (target : S → Z) (decode : Y → Z) {ζ : ℝ},
    (∀ s t, 0 < w s → 0 < w t → target s ≠ target t → ζ ≤ massOverlap (K s) (K t)) →
    ζ * (1 - Finset.univ.sup' Finset.univ_nonempty (pushMass target w)) ≤
      ∑ s, w s * eventMass (K s) {y | decode y ≠ target s}

/-- If a change of channel law makes the decoder correct on every active row,
its mean row KL in nats is at least the prior mass outside a most likely target
times the pairwise overlap floor for distinct targets under the original law. -/
def OverlapSuccessKL : Prop :=
  ∀ {S : Type u} {Y : Type v} {Z : Type l} [Fintype S] [Fintype Y] [Fintype Z]
    [DecidableEq Z] [Nonempty Z] {w : S → ℝ} (_hw : IsProbVec w)
    {K Q : S → Y → ℝ} (_hK : ∀ s, 0 < w s → IsProbVec (K s))
    (_hQ : ∀ s, 0 < w s → IsProbVec (Q s)) (target : S → Z) (decode : Y → Z) {ζ : ℝ},
    (∀ s t, 0 < w s → 0 < w t → target s ≠ target t → ζ ≤ massOverlap (K s) (K t)) →
    (∀ s, 0 < w s → ∀ y, K s y = 0 → Q s y = 0) →
    (∀ s, 0 < w s → ∀ y, decode y ≠ target s → Q s y = 0) →
    ζ * (1 - Finset.univ.sup' Finset.univ_nonempty (pushMass target w)) ≤
      ∑ s, w s * kl (Q s) (K s)

end SublogLookahead.InformationTheory.GraphEntropy
