import Presence.Symmetry
import Presence.Experience

/-!
# How far can repeated comparison take us?

The language allows arbitrary reuse, both constants, negation and the
comparison "different?". An invariant rules out AND at *all* finite depths.
-/
set_option autoImplicit false
namespace Presence
namespace Comparison

inductive Expr where
  | left
  | right
  | lit (v : Bool)
  | flip (x : Expr)
  | different (x y : Expr)

def run : Expr → Bool → Bool → Bool
  | .left, a, _ => a
  | .right, _, b => b
  | .lit v, _, _ => v
  | .flip x, a, b => !(run x a b)
  | .different x y, a, b => run x a b ^^ run y a b

private theorem flip_pair : ∀ a b : Bool, ((!a) ^^ (!b)) = (a ^^ b) := by decide
private theorem regroup : ∀ a b c d : Bool,
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide

/-- Changing b has the same effect (flip or keep) in either row. -/
theorem same_effect (x : Expr) :
    (run x false false ^^ run x false true) =
    (run x true false ^^ run x true true) := by
  induction x with
  | left => rfl
  | right => rfl
  | lit => rfl
  | flip x ih => simp only [run, flip_pair, ih]
  | different x y hx hy =>
    simp only [run]
    rw [regroup, hx, hy, regroup (run x true false) (run x true true)]

theorem no_and : ¬ ∃ x : Expr, ∀ a b, run x a b = (a && b) := by
  rintro ⟨x,h⟩
  have contra := same_effect x
  simp only [h] at contra
  contradiction

theorem only_switch (s : Bool → Bool) (h : ∀ a, s a ≠ a) :
    s = Bool.not ∧ ∀ a, s (s a) = a := by
  have e : s = Bool.not := by
    funext a
    specialize h a
    cases ha : s a <;> cases a <;> simp_all
  rw [e]
  exact ⟨rfl, by decide⟩

end Comparison

namespace Gates
/-- Operational symmetry is a separate assumption. No trace by itself
    constrains the readout unless a rule linking the two is supplied. -/
structure Experiment where
  seen : Trace (Fin 3) Bool
  combine : Gate

theorem same_evidence_different_power :
    ∃ x y : Experiment, x.seen = y.seen ∧
      x.seen.Profile true true true ∧ Universal x.combine ∧ ¬ Universal y.combine := by
  let e := Trace.sample true true true
  refine ⟨⟨e, marked true⟩, ⟨e, fun a _ => !a⟩, rfl, ?_, marked_universal true,
    swap_obstruction (fun _ _ => rfl)⟩
  exact Trace.sample_profile true true true (fun _ => rfl)

end Gates
end Presence
