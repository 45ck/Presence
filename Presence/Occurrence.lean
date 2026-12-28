import Presence.Diagonal

/-!
# A new occurrence can have the same quality

Grant a formal act of pairing, with a result distinct from both inputs.
Keep that act and all original observations fixed while varying the rule
for reading the quality of a pair.
-/
set_option autoImplicit false
namespace Presence.Occurrence
open Gates FromExperience Diagonal

/-- Leaves can name individual occurrences, including different
    occurrences that have the same quality. -/
inductive Event (A : Type) where
  | leaf (a : A)
  | pair (left right : Event A)

variable {A Q : Type}
open Event

/-- No finite pairing tree is one of its own immediate parts.
    This argument needs no time order or numerical measure. -/
theorem pair_is_new (l r : Event A) : pair l r ≠ l ∧ pair l r ≠ r := by
  constructor
  · induction l generalizing r with
    | leaf => intro h; cases h
    | pair x y ih _ => exact fun h => ih y (Event.pair.inj h).1
  · induction r generalizing l with
    | leaf => intro h; cases h
    | pair x y _ ih => exact fun h => ih x (Event.pair.inj h).2

/-- A reading assigns qualities to events, including the new ones. -/
def read (base : A → Q) (op : Q → Q → Q) : Event A → Q
  | leaf a => base a
  | pair l r => op (read base op l) (read base op r)

/-- Any operation on any quality type extends the original observations
    over this same pairing structure. No laws on the operation are needed. -/
theorem every_operation_extends (base : A → Q) (op : Q → Q → Q) :
    ∃ v : Event A → Q, (∀ a, v (leaf a) = base a) ∧
      ∀ l r, v (pair l r) = op (v l) (v r) :=
  ⟨read base op, fun _ => rfl, fun _ _ => rfl⟩

/-- For every original assignment and every equal-quality pair of leaves,
    AND and NAND agree on all leaves and disagree on the new event.
    The same leaf may be reused, or the leaves may be distinct. -/
theorem same_pair_two_readings (base : A → Bool) (a b : A) (same : base a = base b) :
    let keep := read base Bool.and
    let flip := read base nandGate
    let result := pair (leaf a) (leaf b)
    (∀ c, keep (leaf c) = base c ∧ flip (leaf c) = base c) ∧
    result ≠ leaf a ∧ result ≠ leaf b ∧
    keep result = base a ∧ flip result = !(base a) := by
  have fresh := pair_is_new (leaf a) (leaf b)
  refine ⟨fun _ => ⟨rfl, rfl⟩, fresh.1, fresh.2, ?_, ?_⟩
  · change (base a && base b) = base a
    rw [← same]
    cases base a <;> rfl
  · change nandGate (base a) (base b) = !(base a)
    rw [← same]
    cases base a <;> rfl

/-- Use the actual recorded occurrences as leaves. Every occupied
    trace has such a fresh pair even if there is just one observation. -/
theorem trace_counterexample {I : Type} (e : Trace I Bool) (p : e.Present) :
    let A := {o : I × Bool // e.atIndex o.1 o.2}
    let base : A → Bool := fun a => a.val.2
    ∃ a : A, pair (leaf a) (leaf a) ≠ leaf a ∧
      read base Bool.and (pair (leaf a) (leaf a)) = base a ∧
      read base nandGate (pair (leaf a) (leaf a)) = !(base a) := by
  obtain ⟨i, q, h⟩ := p
  let a : {o : I × Bool // e.atIndex o.1 o.2} := ⟨(i, q), h⟩
  have result := same_pair_two_readings (fun o => o.val.2) a a rfl
  exact ⟨a, result.2.1, result.2.2.2⟩

/-- Even after two rounds, a constructed event cannot be the original
    tree. If the original was a pair, equality would require its two
    children to coincide and the same problem would recur in the child. -/
theorem twice_is_new (e : Event A) : pair (pair e e) (pair e e) ≠ e := by
  induction e with
  | leaf => intro eq; cases eq
  | pair l r ih _ =>
    intro eq
    obtain ⟨left, right⟩ := Event.pair.inj eq
    have same : l = r := left.symm.trans right
    cases same
    exact ih left

/-- A flip can restore the starting quality only at a different event.
    The reading therefore identifies distinct trees. -/
theorem restored_quality_new_event (base : A → Bool) (g : Gate) (flip : Flips g)
    (e : Event A) :
    let twice := pair (pair e e) (pair e e)
    twice ≠ e ∧ read base g twice = read base g e :=
  ⟨twice_is_new e, ((flips_iff_restores_and_changes g).mp flip).1 (read base g e)⟩

end Presence.Occurrence
