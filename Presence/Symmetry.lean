import Presence.Gates

/-!
# Is the operation forced?

Swapping the two names preserves equality, repeated use, and formation of
ordered pairs. If the output swaps too, every circuit built from the
operation inherits this symmetry. A constant function cannot have it.
-/
set_option autoImplicit false
namespace Presence.Gates

variable {g : Gate} {n : Nat}

def SymmetricUnderSwap (g : Gate) := ∀ a b, g (!a) (!b) = !(g a b)

theorem eval_swap (h : SymmetricUnderSwap g) (t : Term n) (ρ : Input n) :
    eval g (fun i => !ρ i) t = !(eval g ρ t) := by
  induction t with
  | var => rfl
  | app _ _ hl hr => exact (congr (congrArg g hl) hr).trans (h _ _)

theorem swap_obstruction (h : SymmetricUnderSwap g) : ¬Universal g := by
  intro u
  obtain ⟨t, ht⟩ := u 0 (fun _ => false)
  have hs := eval_swap h t (fun _ => false)
  rw [ht, ht] at hs
  contradiction

theorem marked_swap (m a b : Bool) :
    marked (!m) (!a) (!b) = !(marked m a b) := by
  cases m <;> cases a <;> cases b <;> rfl

theorem fixed_obstruction (v : Bool) (hv : g v v = v) : ¬Universal g := by
  intro u
  obtain ⟨t, ht⟩ := u 0 (fun _ => !v)
  have keep : ∀ e : Term 1, eval g (fun _ => v) e = v := by
    intro e
    induction e with
    | var => rfl
    | app _ _ hl hr => exact (congr (congrArg g hl) hr).trans hv
  have bad := (keep t).symm.trans (ht (fun _ => v))
  cases v <;> contradiction

/-- Necessity uses only the two constant functions of one variable.
    The compiler proves sufficiency at *every* positive finite arity. -/
theorem universal_iff_marked (g : Gate) :
    Universal g ↔ ∃ m, g = marked m := by
  constructor
  · intro u
    have ff : g false false = true := by
      cases h : g false false with
      | false => exact (fixed_obstruction false h u).elim
      | true => rfl
    have tt : g true true = false := by
      cases h : g true true with
      | false => rfl
      | true => exact (fixed_obstruction true h u).elim
    have same : g false true = g true false := by
      by_cases eq : g false true = g true false
      · exact eq
      apply False.elim
      apply swap_obstruction _ u
      intro a b
      cases h : g false true <;> cases k : g true false <;>
        cases a <;> cases b <;> simp_all
    refine ⟨g false true, ?_⟩
    funext a b
    cases h : g false true <;> cases a <;> cases b <;> simp_all [marked]
  · rintro ⟨m, rfl⟩
    exact marked_universal m

theorem classification (g : Gate) :
    Universal g ↔ g = nandGate ∨ g = norGate := by
  rw [universal_iff_marked]
  constructor
  · rintro ⟨m, rfl⟩
    cases m
    · exact Or.inr mark_false
    · exact Or.inl mark_true
  · rintro (h | h)
    · exact ⟨true, h.trans mark_true.symm⟩
    · exact ⟨false, h.trans mark_false.symm⟩

/-- An actual pair operation with complement available by repetition,
    yet no ability to express every Boolean function. -/
theorem diagonal_flip_insufficient :
    ∃ f : Gate, (∀ x, f x x = !x) ∧ ¬Universal f :=
  ⟨fun a _ => !a, fun _ => rfl, swap_obstruction (fun _ _ => rfl)⟩

end Presence.Gates
