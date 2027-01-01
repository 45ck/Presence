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

section
open Presence.Diagonal Presence.Occurrence Presence.Grouping

-- Different occurrences of the same quality, then one occurrence reused.
example : Event.leaf false ≠ Event.leaf true := by
  intro h
  cases h
example : read (fun _ : Bool => true) Bool.and (.pair (.leaf false) (.leaf true)) = true ∧
    read (fun _ : Bool => true) nandGate (.pair (.leaf false) (.leaf true)) = false :=
  ⟨rfl, rfl⟩
example : read id Bool.and (.pair (.leaf false) (.leaf false)) = false ∧
    read id nandGate (.pair (.leaf false) (.leaf false)) = true := ⟨rfl, rfl⟩

-- Start with a composite event. Its value is restored, its tree grows.
example :
    let e := Event.pair (.leaf true) (.leaf false)
    let t := Event.pair e e
    Event.pair t t ≠ e ∧ read id nandGate (.pair t t) = read id nandGate e :=
  restored_quality_new_event id nandGate (by unfold Flips; decide) _

-- With a single observed quality, preserving co-presence is a real restriction.
example : Observed (I := Unit) ⟨fun _ q => q = false⟩ Bool.and :=
  (every_trace_admits_and _).1
example : ¬Observed (I := Unit) ⟨fun _ q => q = false⟩ nandGate :=
  fun h => Bool.false_ne_true (h () false false rfl rfl).symm
example : ∀ (I : Type) (e : Trace I Bool), Observed e Bool.or :=
  (observed_everywhere_iff _).mpr (by decide)

-- Reversal needs both tests. For NAND and NOR they hold together.
example : Restores Bool.and ∧ ¬ChangesSome Bool.and :=
  by unfold Restores ChangesSome; decide
example : ChangesSome Bool.xor ∧ ¬Restores Bool.xor :=
  by unfold ChangesSome Restores; decide
example (m : Bool) : Restores (marked m) ∧ ChangesSome (marked m) :=
  (flips_iff_restores_and_changes _).mp ((universal_iff_two_laws _).mp
    (marked_universal m)).1
example : Regroups Bool.and := by unfold Regroups; decide
example : ¬ Regroups nandGate := flip_precludes_regrouping _ (by unfold Flips; decide)
example : ¬ Regroups norGate := flip_precludes_regrouping _ (by unfold Flips; decide)
-- A larger alphabet with a fixed-point-free opposite.
example (op : Bool × Bool → Bool × Bool → Bool × Bool)
    (h : ∀ x, op x x = (!x.1, x.2)) : ¬ Regroups op := by
  apply opposite_precludes_regrouping op (false, false) (fun x => (!x.1, x.2)) _ _ h
  · rintro ⟨a, b⟩; cases a <;> rfl
  · rintro ⟨a, b⟩ eq
    have bad : (!a) = a := congrArg Prod.fst eq
    cases a <;> contradiction

#print axioms Presence.Occurrence.trace_counterexample
#print axioms Presence.Diagonal.flips_iff_restores_and_changes
#print axioms Presence.Diagonal.observed_everywhere_iff
#print axioms Presence.Grouping.opposite_precludes_regrouping
end

section
open Presence.History Presence.Dynamics Presence.Diagonal Presence.Observation

-- All three original observational features can persist unchanged.
example : (stay full 0).Profile true true true ∧ ¬ Changes (stay full) :=
  ⟨full_profile, stay_unchanged _⟩
example : ¬ Returns (stay false) :=
  fun r => stay_unchanged _ (return_requires_change r)
example : Changes (depart true false) ∧ ¬ Returns (depart true false) :=
  ⟨⟨0, by decide⟩, depart_never_returns _ _⟩
example : Returns (visit true false) := ⟨0, 2, by decide, by decide, rfl⟩

-- The same readings are compatible with both a universal gate and a
-- gate that ignores one position. The diagonal alone cannot tell.
example : Driven lamp nandGate ∧ Driven lamp (fun x _ => !x) := by
  refine ⟨?_, fun _ => rfl⟩
  intro n
  change (!(lamp n)) = nandGate (lamp n) (lamp n)
  cases lamp n <;> rfl
example : Universal nandGate := by
  apply (universal_iff_return_and_both (s := lamp) (g := nandGate) ?_).mpr
  · exact ⟨⟨0, 2, by decide, by decide, rfl⟩, by unfold Intrinsic.UsesBoth; decide⟩
  · intro n
    change (!(lamp n)) = nandGate (lamp n) (lamp n)
    cases lamp n <;> rfl
example : ¬ Universal (fun x _ => !x) := by
  intro u
  have both := ((universal_iff_return_and_both
    (s := lamp) (g := fun x _ => !x) (fun _ => rfl)).mp u).2
  obtain ⟨x, diff⟩ := both.2
  exact diff rfl

-- A-B-A-A is an actual return but refutes a fixed visible successor.
example : Returns (light ∘ path) ∧ ¬ SameSuccessor (light ∘ path) :=
  ⟨⟨0, 2, by decide, by decide, rfl⟩, fun h => Bool.false_ne_true (h 2 0 rfl)⟩
example : ¬ ReflectsReturn light :=
  fun h => (show Phase.finish ≠ Phase.start by intro eq; cases eq)
    (h .start .middle .finish Bool.false_ne_true rfl)
example : ReflectsReturn (id : Bool → Bool) := fun _ _ _ _ eq => eq

-- With a third possible quality, even a deterministic return need not
-- restore the starting quality in two steps.
def rotatePhase : Phase → Phase
  | .start => .middle
  | .middle => .finish
  | .finish => .start

def cyclePhase : Nat → Phase
  | 0 => .start
  | n + 1 => rotatePhase (cyclePhase n)

example : SameSuccessor cyclePhase ∧ Returns cyclePhase ∧ cyclePhase 2 ≠ cyclePhase 0 := by
  refine ⟨fun _ _ eq => congrArg rotatePhase eq, ⟨0, 3, by decide, ?_, rfl⟩, ?_⟩
  · intro eq; cases eq
  · intro eq; cases eq

#print axioms Presence.History.present_only
#print axioms Presence.History.same_prefix_opposite_futures
#print axioms Presence.Dynamics.return_iff_alternates
#print axioms Presence.Dynamics.return_iff_tests
#print axioms Presence.Dynamics.indistinguishable_constant_run
#print axioms Presence.Observation.reflects_return_iff
#print axioms Presence.Observation.visible_return_without_visible_rule
end

section
open Presence.Revision Presence.History
-- All three records end in 0. Knowing the first bit leaves the
-- middle question open, even with unrestricted decoding.
example : Resolves (keep now first) first := known_question _ _
example : ¬ Resolves (keep now first) middle :=
  fun h => one_bit_fails first ⟨known_question _ _, h⟩

-- Remembering whether the first value differs from the present
-- also works. A bit may use opposite conventions in different groups.
example : Resolves (keep now (fun s => first s ^^ now s)) first := by
  apply (repair_iff _ _ _).mpr
  intro x y same diff
  change (first x ^^ now x) ≠ (first y ^^ now y)
  rw [same]
  exact (show ∀ a b c : Bool, a ≠ b → (a ^^ c) ≠ (b ^^ c) by decide) _ _ _ diff

-- Did a change occur on each of the first two transitions?
example : Resolves (keep now (keep first middle))
    (fun s => (first s != middle s) && (middle s != now s)) :=
  (two_questions_iff _).mp two_bits_suffice (fun a b c => (a != b) && (b != c))

-- Household interpretation. Either worker can staff the one shift.
-- Exactly one can provide care. True means A and false means B.
-- Everyone initially sees only that staffing is possible.
def staffing : Bool → Bool := fun _ => true
def dispatch (carer : Bool) : Bool := !carer

example : Resolves staffing staffing := (resolves_bit_iff _ _).mpr (Inquiry.entails_refl _)
example : ¬ Resolves staffing dispatch :=
  fun h => (Ne.symm Bool.false_ne_true) ((resolves_iff _ _).mp h false true rfl)
example : Resolves (keep staffing id) dispatch :=
  (resolves_iff _ _).mpr fun _ _ eq => congrArg Bool.not (congrArg Prod.snd eq)

-- The flag leaks the carer's identity even when no data is sent
-- in the payload. Unrestricted delivery loss defeats a guarantee
-- even if a delivered report names the correct carer.
example : Resolves (keep staffing (report id (fun _ => ()))) dispatch := by
  apply (blank_iff _ _ _).mpr
  exact (resolves_iff _ _).mpr fun _ _ eq => congrArg Bool.not (congrArg Prod.snd eq)

example : ¬ Resolves (keep (fun p : Bool × Bool => staffing p.1)
    (report Prod.snd (fun p => p.1))) (fun p => dispatch p.1) := by
  intro h
  have unsupported := (arbitrary_loss_iff staffing id dispatch).mp h
  exact (Ne.symm Bool.false_ne_true) ((resolves_iff _ _).mp unsupported false true rfl)

#print axioms Presence.Revision.bit_partition
#print axioms Presence.Revision.one_bit_fails
#print axioms Presence.Revision.two_questions_iff
end

section
open Presence.Purpose Presence.Purpose.Fan

-- The first negative response terminates the interview immediately.
#guard run fan .timer diagnose == ([Trial.overtime], false)
#guard run fan .lamp diagnose == ([Trial.overtime, Trial.falseAlarm], false)
#guard run fan .cool diagnose == ([Trial.overtime, Trial.falseAlarm], true)

-- The additional rival follows the same path and gets a false positive.
#guard run humidFan none diagnose == run humidFan (some .cool) diagnose
#guard dryBusy none != dryBusy (some .cool)
example : ¬ Correct humidFan diagnose reallyCooling :=
  fun h => humidity_obstruction ⟨diagnose, h⟩

#print axioms Presence.Purpose.forced
#print axioms Presence.Purpose.Fan.both_needed
#print axioms Presence.Purpose.Fan.humidity_obstruction
end
