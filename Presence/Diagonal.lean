import Presence.Combination

/-!
# What must happen on repeated inputs?

The diagonal of a binary operation is its behaviour on equal pairs.
We test the proposed flip without assuming universality.
-/
set_option autoImplicit false
namespace Presence.Diagonal
open Gates FromExperience Intrinsic

/-- The two repeated cases can still be told apart from their answers. -/
def Separates (g : Gate) : Prop := g false false ≠ g true true

/-- At least one repeated input changes value. -/
def ChangesSome (g : Gate) : Prop := ∃ x, g x x ≠ x

/-- Applying the diagonal to its own result recovers the starting value. -/
def Restores (g : Gate) : Prop := ∀ x, g (g x x) (g x x) = x

/-- Once there are only two answers, ruling out the input on *every*
    repeated pair already says exactly what negation says. -/
theorem flips_iff_always_changes (g : Gate) :
    Flips g ↔ ∀ x, g x x ≠ x := by
  have bit : ∀ x y : Bool, y = (!x) ↔ y ≠ x := by decide
  exact ⟨fun h x => (bit x _).mp (h x), fun h x => (bit x _).mpr (h x)⟩

/-- Separation leaves just two possibilities, keeping both values or
    exchanging them. One observed change rules out the first. -/
theorem flips_iff_separates_and_changes (g : Gate) :
    Flips g ↔ Separates g ∧ ChangesSome g := by
  constructor
  · intro h
    exact ⟨by unfold Separates; rw [h false, h true]; decide,
      false, (flips_iff_always_changes g).mp h false⟩
  · rintro ⟨sep, x, change⟩
    unfold Separates at sep
    have table : ∀ a b : Bool, a ≠ b → (a ≠ false ∨ b ≠ true) →
        a = true ∧ b = false := by decide
    have rows := table _ _ sep (by cases x; exact .inl change; exact .inr change)
    intro y
    cases y
    · exact rows.1
    · exact rows.2

/-- On two values, keeping the repeated cases distinguishable is
    equivalent to restoring every starting value after two rounds. -/
theorem restores_iff_separates (g : Gate) : Restores g ↔ Separates g := by
  constructor
  · intro twice same
    exact Bool.false_ne_true ((twice false).symm.trans
      ((congrArg (fun v => g v v) same).trans (twice true)))
  · intro sep
    have table : ∀ a b : Bool, a ≠ b →
        (a = false ∧ b = true) ∨ (a = true ∧ b = false) := by decide
    let d := fun x => g x x
    rcases table _ _ sep with ⟨ff, tt⟩ | ⟨ff, tt⟩
    · intro x
      cases x
      · exact (congrArg d ff).trans ff
      · exact (congrArg d tt).trans tt
    · intro x
      cases x
      · exact (congrArg d ff).trans tt
      · exact (congrArg d tt).trans ff

/-- A version phrased as two experiments. Does repeating the operation
    on its result undo it? Does it change any value in the first place? -/
theorem flips_iff_restores_and_changes (g : Gate) :
    Flips g ↔ Restores g ∧ ChangesSome g :=
  (flips_iff_separates_and_changes g).trans
    (and_congr (restores_iff_separates g).symm Iff.rfl)

/-- AND remembers the repeated value. XOR loses it. Both depend on
    both arguments and ignore their order. Each fails a different test. -/
theorem independent_tests :
    (UsesBoth Bool.and ∧ OrderFree Bool.and ∧ Restores Bool.and ∧
      Separates Bool.and ∧ ¬ChangesSome Bool.and ∧ ¬Flips Bool.and) ∧
    (UsesBoth Bool.xor ∧ OrderFree Bool.xor ∧ ¬Restores Bool.xor ∧
      ¬Separates Bool.xor ∧ ChangesSome Bool.xor ∧ ¬Flips Bool.xor) := by
  unfold UsesBoth OrderFree Restores Separates ChangesSome Flips
  decide

/-- Even if the output has to be present at the same index, every trace
    admits one and the same symmetric, two-input, non-flipping rule. -/
theorem every_trace_admits_and {I : Type} (e : Trace I Bool) :
    Observed e Bool.and ∧ UsesBoth Bool.and ∧ OrderFree Bool.and ∧
    (∀ x, (x && x) = x) ∧ ¬Flips Bool.and := by
  refine ⟨?_, ?_⟩
  · intro i x y hx hy
    cases x
    · exact hx
    · exact hy
  · unfold UsesBoth OrderFree Flips
    decide

/-- A stronger demand is to preserve co-presence in *every* possible
    trace. The singleton traces force both diagonal entries to stay put.
    Conversely, on unequal Boolean inputs either output is already there. -/
theorem observed_everywhere_iff (g : Gate) :
    (∀ (I : Type) (e : Trace I Bool), Observed e g) ↔ ∀ x, g x x = x := by
  constructor
  · intro h x
    exact h Unit ⟨fun _ q => q = x⟩ () x x rfl rfl
  · intro keep I e i x y hx hy
    have input : g x y = x ∨ g x y = y := by
      cases x <;> cases y
      · exact .inl (keep false)
      · cases g false true <;> decide
      · cases g true false <;> decide
      · exact .inl (keep true)
    rcases input with h | h
    · rw [h]; exact hx
    · rw [h]; exact hy

/-- A conditional route back to the original expressiveness theorem. -/
theorem universal_iff_restores_changes_uses_both (g : Gate) :
    Universal g ↔ Restores g ∧ ChangesSome g ∧ UsesBoth g := by
  rw [universal_iff_flips_and_uses_both, flips_iff_restores_and_changes, and_assoc]

end Presence.Diagonal
