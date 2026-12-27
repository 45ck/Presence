import Init

/-! # Acts of questioning, information, and a bound on a catalogue -/
set_option autoImplicit false
namespace Presence.Inquiry

/-- An act supplies its own witness. Answering is a separate predicate. -/
theorem asking {Act : Type} (asks : Act → Prop) (a : Act) (ha : asks a) :
    ∃ x, asks x := ⟨a, ha⟩

theorem unanswered :
    ∃ asks answers : Unit → Prop, (∃ a, asks a) ∧ ¬∃ a, answers a :=
  ⟨fun _ => True, fun _ => False, ⟨(), trivial⟩, fun ⟨_, h⟩ => h⟩

/-- The performative challenge is conditional on a reason succeeding. -/
theorem successful_reason {R : Type} (supports : R → Prop) (r : R)
    (h : supports r) : ¬(∀ x, ¬supports x) := fun deny => deny r h

variable {W I : Type}
abbrev Question (W : Type) := W → Bool

/-- A piece of information restricts the possible cases. -/
def Settled (q : Question W) (info : W → Prop) :=
  ∀ x y, info x → info y → q x = q y

def Entails (q r : Question W) :=
  ∀ info, Settled q info → Settled r info

theorem entails_refl (q : Question W) : Entails q q := fun _ h => h

theorem entails_trans {p q r : Question W} (pq : Entails p q) (qr : Entails q r) :
    Entails p r := fun t h => qr t (pq t h)

/-- The information order can be read directly from the partition. -/
theorem entails_iff (q r : Question W) :
    Entails q r ↔ ∀ x y, q x = q y → r x = r y := by
  constructor
  · intro h x y eq
    exact h (fun w => q x = q w) (fun _ _ ha hb => ha.symm.trans hb) x y rfl eq
  · exact fun h _ settled x y hx hy => h x y (settled x y hx hy)

def SameIssue (q r : Question W) :=
  ∀ x y, q x = q y ↔ r x = r y

theorem reverse_labels (q : Question W) : SameIssue q (fun w => !q w) := by
  intro x y
  change q x = q y ↔ (!q x) = (!q y)
  cases q x <;> cases q y <;> decide

/-- The issue domain must support one reference case plus a case per
    index. The new test must also be expressible for this argument to apply. -/
def escape (list : I → Question (Option I)) : Question (Option I)
  | none => false
  | some i => list i none == list i (some i)

theorem outside_catalogue (list : I → Question (Option I)) (i : I) :
    ¬SameIssue (escape list) (list i) := by
  intro h
  have eq := h none (some i)
  simp only [escape] at eq
  cases h₀ : list i none <;> cases h₁ : list i (some i) <;>
    simp [h₀, h₁] at eq

/-- Without the extra premise the diagonal might be a constant question. -/
theorem escape_splits (list : I → Question (Option I)) (i : I)
    (h : list i none = list i (some i)) :
    escape list none ≠ escape list (some i) := by
  simp [escape, h]

/-- In a two-card game the same spoken answer has different consequences
    under keep and discard instructions. -/
def kept (discard reply : Bool) := if discard then !reply else reply

theorem keep_discard : ∀ discard reply, kept discard reply = (discard ^^ reply) := by
  decide

theorem same_reply_different_result : ∀ reply, kept true reply ≠ kept false reply := by
  decide

end Presence.Inquiry
