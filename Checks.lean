import Presence

/-! Run with `lake env lean Checks.lean` from the root after `lake build`. -/
open Presence
open Presence.Gates

-- Each additional feature is an assertion about what was recorded.
example : ∃ (I Q : Type) (e : Trace I Q), e.Profile false false false :=
  (Trace.profiles _ _ _).mpr (by decide)
example : ∃ (I Q : Type) (e : Trace I Q), e.Profile true true false :=
  (Trace.profiles _ _ _).mpr (by decide)
example : ¬ ∃ (I Q : Type) (e : Trace I Q), e.Profile false true true :=
  fun h => Bool.false_ne_true ((Trace.profiles _ _ _).mp h rfl)

-- Test the actual compiler, including its zero-remaining-variables case.
def majority (v : Input 3) :=
  (v 0 && v 1) || (v 0 && v 2) || (v 1 && v 2)

def circuit (side : Bool) : Term 3 := compile side (.var 0) 3 majority Term.var

example (m : Bool) (v : Input 3) : eval (marked m) v (circuit m) = majority v :=
  compile_correct m (.var 0) v 3 majority Term.var

#guard eval nandGate (fun i => i.val != 1) (circuit true)
#guard !(eval norGate (fun i => i.val == 1) (circuit false))
#guard eval norGate (fun _ => true) (circuit false)
#guard !(eval nandGate (fun _ => false) (circuit true))

-- NAND and NOR both satisfy the two laws. Bitwise comparison does not.
example : Universal nandGate := (universal_iff_two_laws _).mpr (by decide)
example : Universal norGate := (universal_iff_two_laws _).mpr (by decide)
example : ¬ Universal (fun a b => a ^^ b) := fixed_obstruction false rfl

open Presence.Arithmetic
-- Little-endian. Empty input, a carry chain, unequal lengths and padding.
#guard add [] [] false == []
#guard add [] [] true == [true]
#guard add [true,true,true,true] [true] false == [false,false,false,false,true]
#guard value (add [false,true] [true,false,true,true] true) == 16
#guard value (add [true,false,false] [] false) == 1
#guard Counting.counting.times 6 7 == 42

#print axioms Presence.Trace.profiles
#print axioms Presence.Account.knowledge_underdetermined
#print axioms Presence.Proof.diagonal_limit
#print axioms Presence.Inquiry.outside_catalogue
#print axioms Presence.Gates.same_evidence_different_power
#print axioms Presence.Gates.swap_obstruction
#print axioms Presence.Comparison.no_and
#print axioms Presence.Gates.compile_correct
#print axioms Presence.Gates.universal_iff_two_laws
#print axioms Presence.Counting.Recursor.induction_rule
#print axioms Presence.Arithmetic.add_value
#print axioms Presence.Reason.sound

-- The four combinations of the gate laws are compatible with the same record.
open Presence.FromExperience Presence.Evidence
example (f s : Bool) : ∃ g, Observed full g ∧
    (Flips g ↔ f = true) ∧ (OrderFree g ↔ s = true) := all_four f s

-- Chronology and a first-singleton convention supply a concrete reference.
#guard firstSolo [] == none
#guard firstSolo [(false,false), (true,true)] == none
#guard firstSolo [(true,true), (true,false), (false,true)] == some false
#guard firstSolo [(false,true), (true,false)] == some true
#guard fromRecord [(true,false)] false true == false
#guard fromRecord [(false,true)] false true == true

-- Partial measurements can settle one law while leaving the other open.
def diagonals : DataTable := fun a b => if a == b then some (!a) else none
def mixedOnly : DataTable := fun a b => if a == b then none else some true
example : Forces diagonals Flips := (forces_flip_iff _).mpr ⟨rfl, rfl⟩
example : ¬ Forces diagonals OrderFree := by
  intro h
  obtain ⟨_, h₁, _⟩ := (forces_order_iff _).mp h
  contradiction
example : Forces mixedOnly OrderFree := (forces_order_iff _).mpr ⟨true, rfl, rfl⟩
example : ¬ Forces mixedOnly Flips := by
  intro h
  have wrong := ((forces_flip_iff _).mp h).1
  contradiction
example : Forces (fun a b => some (nandGate a b)) Universal :=
  (forces_universal_iff _).mpr ⟨rfl, rfl, true, rfl, rfl⟩
example : Forces (fun a b => some (norGate a b)) Universal :=
  (forces_universal_iff _).mpr ⟨rfl, rfl, false, rfl, rfl⟩
example : ¬ Forces diagonals Universal := missing_row diagonals false true rfl

#print axioms Presence.FromExperience.all_four
#print axioms Presence.FromExperience.neutral_universal_iff
#print axioms Presence.FromExperience.finite_selection_iff
#print axioms Presence.Evidence.forces_universal_iff

-- No first index. A record can pass the earlier ordered test and fail here.
section
open Presence.Intrinsic
example : ¬ ∃ read, IgnoresOrder read ∧ RenamesAt read balancedExample ∧
    Universal (read balancedExample) :=
  fun h => ordered_is_weaker.2.2 ((selection_iff _).mp h)

example : ¬ Unbalanced [] := fun h => h (.refl _)
example : ¬ Unbalanced [both, onlyOne, both, onlyZero] :=
  fun h => h ((balanced_iff _).mpr rfl)
example : Unbalanced [onlyOne, both, onlyZero, onlyOne] :=
  (unbalanced_iff _).mpr (by decide)
example : Unbalanced [onlyZero] := (unbalanced_iff _).mpr (by decide)

-- Reordering preserves the preferred value. Exchanging labels changes it.
#guard heavier [onlyOne, both, onlyZero, onlyOne]
#guard heavier [onlyZero, onlyOne, onlyOne, both]
#guard !(heavier [onlyOne, onlyZero, onlyZero, both])
#guard heavier [(false,false), onlyOne, both]
#guard !(heavier [onlyZero])

-- With the very same preferred value the mixed cases agree and the
-- repeated cases disagree. Both gates use both input positions.
example : UsesBoth (retain true) ∧ UsesBoth (marked true) := by
  unfold UsesBoth
  decide
#guard (byCount [onlyOne] false true) == (keepByCount [onlyOne] false true)
#guard (byCount [onlyOne] true false) == (keepByCount [onlyOne] true false)
#guard (byCount [onlyOne] false false) != (keepByCount [onlyOne] false false)
#guard (byCount [onlyOne] true true) != (keepByCount [onlyOne] true true)
example : UsesBoth (directed false) ∧ ¬OrderFree (directed false) :=
  ⟨(directed_counterexample false).1, (directed_counterexample false).2.1⟩
example : ¬ UsesBoth (fun a _ => !a) := by
  unfold UsesBoth
  decide

#print axioms Presence.Intrinsic.selection_iff
#print axioms Presence.Intrinsic.any_table
#print axioms Presence.Intrinsic.no_record_forces_both
#print axioms Presence.Intrinsic.universal_iff_flips_and_uses_both
#print axioms Presence.Intrinsic.same_anchor_opposite_diagonals
#print axioms Presence.Intrinsic.observed_neutral_impossible
end
