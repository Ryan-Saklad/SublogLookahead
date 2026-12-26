module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Basic

@[expose] public section

namespace SublogLookahead.Systems.Logging

open Filter
open scoped Topology

universe u v w

/-- A strict cutoff for the whole-word success of finite deadline codes with
sublogarithmic lookahead. The decoder family and its success law specify the
operational model. Message rates use natural logarithms. -/
def SublogarithmicReplayConverse {X : Type u}
    (Decoder : ℕ → ℕ → Type v → Type w)
    (success : ∀ {n d : ℕ} {M : Type v}, ((Fin n → X) → M) → Decoder n d M → ℝ)
    (cutoff : ℝ) : Prop :=
  ∀ (d : ℕ → ℕ), Tendsto (fun n : ℕ => (d n : ℝ) / Real.log n) atTop (𝓝 0) →
    ∀ (M : ℕ → Type v) [∀ n, Fintype (M n)] (enc : ∀ n, (Fin n → X) → M n)
      (dec : ∀ n, Decoder n (d n) (M n)) (r : ℝ),
    r < cutoff →
    (∀ᶠ n : ℕ in atTop, Real.log (Fintype.card (M n)) ≤ (n : ℝ) * r) →
    Tendsto (fun n => success (enc n) (dec n)) atTop (𝓝 0)

end SublogLookahead.Systems.Logging
