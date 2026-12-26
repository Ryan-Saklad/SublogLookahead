module

public import Init

@[expose] public section

/-!
# Programs and their execution

A *program* has finitely many variables `V : Fin n → Type`, with heterogeneous
value types. The structural equation of variable `i` reads every earlier variable
(a `Prefix V i`) and one shared unit of exogenous noise `U`. Lean's well-founded
recursion on the variable index gives the unique solution `Program.eval`.

* `Assignment V` is a value for every variable; `Prefix V i` a value for every
  variable before `i`; `restrict a i` reads the prefix of an assignment.
* `Program.eval p u` solves the equations at the noise unit `u`; `Program.eval_eq`
  is the fixed-point equation and `Program.unique` says it is the only solution.

Token rollouts are programs (`Foundations/Sequence/ProgramBridge.lean`), and hard
interventions act on programs by `clamp` (`Foundations/Sequence/Intervention.lean`).
-/

namespace SublogLookahead.Foundations.Execution

universe u v

/-- A value for every variable. -/
abbrev Assignment {n : Nat} (V : Fin n → Type v) := (i : Fin n) → V i

/-- A value for every variable before `i`. -/
abbrev Prefix {n : Nat} (V : Fin n → Type v) (i : Fin n) :=
  (j : Fin n) → j < i → V j

/-- The prefix of an assignment before variable `i`. -/
def restrict {n : Nat} {V : Fin n → Type v} (a : Assignment V) (i : Fin n) :
    Prefix V i := fun j _ => a j

/-- Finite-precision agents specialize to variable ranges admitting a finite
enumeration. -/
def FiniteRanges {n : Nat} (V : Fin n → Type v) : Prop :=
  ∀ i, ∃ k : Nat, ∃ enum : Fin k → V i, ∀ x, ∃ j, enum j = x

/-- Structural equations: each variable is a function of the earlier variables and
one shared noise unit. -/
structure Program (U : Type u) {n : Nat} (V : Fin n → Type v) where
  step (i : Fin n) : Prefix V i → U → V i

namespace Program

variable {n : Nat} {V : Fin n → Type v} {U : Type u}

/-- The solution of the structural equations at a noise unit. -/
def eval (p : Program U V) (unit : U) (i : Fin n) : V i :=
  p.step i (fun j _ => eval p unit j) unit
termination_by i.val
decreasing_by assumption

theorem eval_eq (p : Program U V) (unit : U) (i : Fin n) :
    p.eval unit i = p.step i (restrict (p.eval unit) i) unit := by
  rw [eval]
  rfl

theorem unique_at (p : Program U V) (unit : U) (a : Assignment V)
    (solves : ∀ i, a i = p.step i (restrict a i) unit) (i : Fin n) :
    a i = p.eval unit i := by
  rw [solves i, p.eval_eq]
  apply congrArg (fun pre => p.step i pre unit)
  funext j hj
  exact unique_at p unit a solves j
termination_by i.val
decreasing_by exact hj

/-- Any assignment solving the structural equations is the program's solution. -/
theorem unique (p : Program U V) (unit : U) (a : Assignment V)
    (solves : ∀ i, a i = p.step i (restrict a i) unit) : a = p.eval unit :=
  funext (p.unique_at unit a solves)

end Program

end SublogLookahead.Foundations.Execution
