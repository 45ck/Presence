import Presence.Comparison

/-! # Which extra use of a distinction makes a difference? -/
set_option autoImplicit false
namespace Presence

namespace Unary
/-- A system that permits arbitrary unary operations and constants but
    has no operation that reads two results at once. -/
inductive Expr where
  | x
  | y
  | lit (b : Bool)
  | apply (f : Bool → Bool) (e : Expr)

def run : Expr → Bool → Bool → Bool
  | .x, a, _ => a
  | .y, _, b => b
  | .lit b, _, _ => b
  | .apply f e, a, b => f (run e a b)

theorem ignores_input (e : Expr) :
    (∀ a b b', run e a b = run e a b') ∨
    (∀ a a' b, run e a b = run e a' b) := by
  induction e with
  | x => exact Or.inl (fun _ _ _ => rfl)
  | y => exact Or.inr (fun _ _ _ => rfl)
  | lit => exact Or.inl (fun _ _ _ => rfl)
  | apply f e ih =>
    cases ih with
    | inl h => exact Or.inl (fun a b c => congrArg f (h a b c))
    | inr h => exact Or.inr (fun a b c => congrArg f (h a b c))

theorem no_and : ¬ ∃ e : Expr, ∀ a b, run e a b = (a && b) := by
  rintro ⟨e, h⟩
  rcases ignores_input e with left | right
  · have contra := left true false true
    simp [h] at contra
  · have contra := right false true true
    simp [h] at contra
end Unary

namespace Gates
/-- The new primitive compares *whole pairs* in one step, with a named
    reference side and an explicit convention for the result. -/
def pairReadout (reference : Bool) : Gate := fun a b =>
  if (a,b) = (reference,reference) then !reference else reference

theorem pair_rule (r : Bool) : pairReadout r = marked r := by
  funext a b
  cases r <;> cases a <;> cases b <;> rfl

theorem pair_readout_universal (r : Bool) : Universal (pairReadout r) := by
  rw [pair_rule]
  exact marked_universal r

/-- Even observing every row but one can leave universality open.
    The excepted ordered pair is (false,true). Both operations flip
    repeated inputs. A single unseen mixed case changes the conclusion. -/
theorem three_rows_insufficient :
    ∃ f g : Gate, Universal f ∧ ¬Universal g ∧
      (∀ x, f x x = !x) ∧ (∀ a b, (a,b) ≠ (false,true) → f a b = g a b) := by
  refine ⟨nandGate, fun _ b => !b, (classification _).mpr (.inl rfl),
    swap_obstruction (fun _ _ => rfl), ?_, ?_⟩
  · decide
  · intro a b
    cases a <;> cases b <;> decide

/-- Two local laws suffice. Swapping *input positions* is quite different
    from swapping the *names of the two values* in swap_obstruction. -/
theorem universal_iff_two_laws (g : Gate) :
    Universal g ↔ (∀ x, g x x = !x) ∧ (∀ a b, g a b = g b a) := by
  constructor
  · intro u
    obtain ⟨m, rfl⟩ := (universal_iff_marked g).mp u
    cases m <;> decide
  · rintro ⟨flip, swap⟩
    apply (universal_iff_marked g).mpr
    refine ⟨g false true, ?_⟩
    have rev := swap true false
    have ff := flip false
    have tt := flip true
    funext a b
    cases h : g false true <;> cases a <;> cases b <;> simp_all [marked]

/-- Dropping either law admits a nonuniversal operation. -/
theorem laws_independent :
    (∃ f : Gate, (∀ x, f x x = !x) ∧ ¬ Universal f) ∧
    (∃ g : Gate, (∀ a b, g a b = g b a) ∧ ¬ Universal g) :=
  ⟨diagonal_flip_insufficient,
    ⟨fun a b => a && b, by decide, fixed_obstruction false rfl⟩⟩

end Gates
end Presence
