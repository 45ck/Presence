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
