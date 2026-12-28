import Presence.Experience

/-!
# What can the present settle about change?

The original trace has no time order. For a stronger test, grant ordered
occasions and a common way to identify a quality across occasions. A value
of Q can also be an entire present field. We can inspect a stream at any index.
-/
set_option autoImplicit false
namespace Presence.History

variable {Q : Type}

/-- Two different qualities at consecutive observations. -/
def Changes (s : Nat → Q) : Prop := ∃ n, s n ≠ s (n + 1)

/-- A departure followed by a return at any later observation.
    A constant stream never meets this condition. -/
def Returns (s : Nat → Q) : Prop :=
  ∃ n m, n + 1 < m ∧ s n ≠ s (n + 1) ∧ s m = s n

theorem return_requires_change {s : Nat → Q} (h : Returns s) : Changes s := by
  obtain ⟨n, _, _, moved, _⟩ := h
  exact ⟨n, moved⟩

def stay (a : Q) : Nat → Q := fun _ => a

def depart (a b : Q) : Nat → Q
  | 0 => a
  | _ + 1 => b

def visit (a b : Q) : Nat → Q
  | 0 => a
  | 1 => b
  | _ + 2 => a

theorem stay_unchanged (a : Q) : ¬ Changes (stay a) := by
  rintro ⟨_, moved⟩
  exact moved rfl

theorem depart_never_returns (a b : Q) : ¬ Returns (depart a b) := by
  rintro ⟨n, m, later, moved, back⟩
  cases m with
  | zero => exact Nat.not_lt_zero _ later
  | succ => exact moved back.symm

/-- Every specified present admits a constant continuation. Grant a
    second possibility and even a common first transition, and a future
    return is still optional. Nothing about a rule of evolution is given. -/
theorem same_present (a b : Q) (different : a ≠ b) :
    (stay a 0 = a ∧ ¬ Changes (stay a)) ∧
    (depart a b 0 = a ∧ Changes (depart a b) ∧ ¬ Returns (depart a b)) ∧
    (visit a b 0 = a ∧ visit a b 1 = depart a b 1 ∧ Returns (visit a b)) :=
  ⟨⟨rfl, stay_unchanged a⟩,
   ⟨rfl, ⟨0, different⟩, depart_never_returns a b⟩,
   ⟨rfl, rfl, ⟨0, 2, by decide, different, rfl⟩⟩⟩

/-- Take the third observation as the present. The current value also
    leaves the past open. All witnesses of movement are in the first
    three positions, and all three histories agree from index two on. -/
theorem same_present_different_pasts (a b : Q) (different : a ≠ b) :
    (∀ n, stay a (n + 2) = a ∧ depart b a (n + 2) = a ∧ visit a b (n + 2) = a) ∧
    ¬ Changes (stay a) ∧
    (depart b a 0 ≠ depart b a 1 ∧ ¬ Returns (depart b a)) ∧
    (visit a b 0 ≠ visit a b 1 ∧ visit a b 2 = visit a b 0) :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, stay_unchanged a,
    ⟨Ne.symm different, depart_never_returns b a⟩, different, rfl⟩

/-- An arbitrary property of the whole current trace survives holding
    the field still, even if it describes contrast or felt movement. -/
theorem present_only {I : Type} (P : Trace I Q → Prop)
    (e : Trace I Q) (given : P e) :
    ∃ s : Nat → Trace I Q, s 0 = e ∧ P (s 0) ∧ ¬ Changes s ∧ ¬ Returns s :=
  ⟨stay e, rfl, given, stay_unchanged e, fun h => stay_unchanged e (return_requires_change h)⟩

/-- Without a law restricting continuations, no finite prefix establishes
    that two more steps will recover the value at its endpoint. -/
theorem same_prefix_opposite_futures (s : Nat → Bool) (n : Nat) :
    ∃ u v : Nat → Bool,
      (∀ i, i ≤ n → u i = s i ∧ v i = s i) ∧
      u (n + 1) = !(s n) ∧ v (n + 1) = !(s n) ∧
      u (n + 2) = s n ∧ v (n + 2) ≠ s n := by
  let extend := fun (last : Bool) (i : Nat) =>
    if i ≤ n then s i else if i = n + 1 then !(s n) else last
  refine ⟨extend (s n), extend (!(s n)), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨if_pos hi, if_pos hi⟩
  · exact (if_neg (Nat.not_succ_le_self n)).trans (if_pos rfl)
  · exact (if_neg (Nat.not_succ_le_self n)).trans (if_pos rfl)
  · have lt : n < n + 2 := Nat.lt_succ_of_lt (Nat.lt_succ_self n)
    exact (if_neg (Nat.not_le_of_lt lt)).trans (if_neg (Nat.succ_ne_self (n + 1)))
  · have lt : n < n + 2 := Nat.lt_succ_of_lt (Nat.lt_succ_self n)
    have eq : extend (!(s n)) (n + 2) = !(s n) :=
      (if_neg (Nat.not_le_of_lt lt)).trans (if_neg (Nat.succ_ne_self (n + 1)))
    exact fun h => (show ∀ x : Bool, (!x) ≠ x by decide) _ (eq.symm.trans h)

end Presence.History
