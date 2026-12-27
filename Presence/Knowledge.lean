import Init

/-!
# Presence, doubt, recognition and proof

Use propositions for commitments and parameters for proposed connections.
These arguments exercise Lean's reasoning rules throughout.
-/
set_option autoImplicit false
namespace Presence

/-- Calling an act a *conscious* doubt supplies the first component. -/
structure ConsciousDoubt (experience doubting : Prop) : Prop where
  conscious : experience
  doubt : doubting

theorem doubt_witness {E D : Prop} (act : ConsciousDoubt E D) : E ∧ ¬¬E :=
  ⟨act.conscious, fun denied => denied act.conscious⟩

/-- In the one-letter Boolean language, conclusions true whenever the
    letter is true have exactly two possible truth tables. -/
theorem one_letter (f : Bool → Bool) :
    f true = true ↔ f = id ∨ f = (fun _ => true) := by
  constructor
  · intro ht
    cases hf : f false
    · left
      funext b
      cases b <;> assumption
    · right
      funext b
      cases b <;> assumption
  · rintro (rfl | rfl) <;> rfl

/-- Existing through appearing, plus factivity, supplies one direction.
    Any sufficiency claim needs the other direction. -/
structure Account where
  occurs : Prop
  appears : Prop
  known : Prop
  coincides : occurs ↔ appears
  factive : known → occurs

namespace Account
theorem known_appears (a : Account) : a.known → a.appears :=
  fun h => a.coincides.mp (a.factive h)

def direct (p : Prop) : Account := ⟨p, p, p, Iff.rfl, id⟩

def withRecognition (p r : Prop) : Account :=
  ⟨p, p, p ∧ r, Iff.rfl, And.left⟩

/-- Same occurrence and same appearance. The interpretations disagree
    about knowledge even with factivity and coincidence fixed. -/
theorem knowledge_underdetermined :
    ∃ a b : Account, a.appears ∧ b.appears ∧ (a.occurs ↔ b.occurs) ∧
      a.known ∧ ¬ b.known :=
  ⟨direct True, withRecognition True False, trivial, trivial,
    Iff.rfl, trivial, fun h => h.2⟩

theorem missing_requirement (a : Account) {X : Prop}
    (needed : a.known → X) (absent : ¬ X) : ¬a.known :=
  fun h => absent (needed h)

theorem recognition_gap (p r : Prop) (hp : p) :
    ((withRecognition p r).appears → (withRecognition p r).known) ↔ r :=
  ⟨fun h => (h hp).2, fun hr h => ⟨h, hr⟩⟩
end Account

/-- A manifestation operator can be factive and still lack positive
    introspection. A second operator on the same domain does have it. -/
def SelfRevealing {α : Type} (M : α → α) (shown : α → Prop) :=
  ∀ x, shown (M x) → shown (M (M x))

theorem reflection_independent :
    ∃ (shown : Nat → Prop) (M N : Nat → Nat),
      (∀ x, shown (M x) → shown x) ∧ (∀ x, shown (N x) → shown x) ∧
      SelfRevealing M shown ∧ ¬SelfRevealing N shown ∧
      shown (M 0) ∧ shown (N 0) := by
  refine ⟨fun i => i < 2, id, Nat.succ, fun _ h => h,
    fun i h => Nat.lt_trans (Nat.lt_succ_self i) h, fun _ h => h, ?_, by decide, by decide⟩
  exact fun h => Nat.lt_irrefl 2 (h 0 (by decide))

theorem idempotent_suffices {α : Type} (M : α → α) (shown : α → Prop)
    (h : ∀ x, M (M x) = M x) : SelfRevealing M shown := by
  intro x hx
  rwa [h]

/-- Diagnostic for an inference rule. Actual truth and an apparent
    judgement alone give no general guarantee of reliability. -/
theorem judgement_can_miss :
    ∃ (actual accepted : Bool → Prop) (p q : Bool),
      (actual p ∧ accepted p) ∧ (accepted q ∧ ¬actual q) :=
  ⟨fun x => x = true, fun _ => True, true, false,
    ⟨rfl, trivial⟩, trivial, Bool.false_ne_true⟩

namespace Proof
/-- Assumptions of a diagonal argument, with syntax and semantics separate.
    Constructing such a sentence in arithmetic is a separate theorem. -/
theorem diagonal_limit {Sentence : Type} (holds proved : Sentence → Prop)
    (sound : ∀ s, proved s → holds s) (g : Sentence)
    (diagonal : holds g ↔ ¬ proved g) :
    holds g ∧ ¬proved g ∧ ¬(∀ s, holds s → proved s) := by
  have no : ¬proved g := fun p => diagonal.mp (sound g p) p
  have yes := diagonal.mpr no
  exact ⟨yes, no, fun complete => no (complete g yes)⟩

/-- Adding one true statement to a sound stock of claims preserves truth.
    The enlarged stock need not be deductively closed. -/
theorem add_true {S : Type} (holds available : S → Prop)
    (sound : ∀ s, available s → holds s) (g : S) (hg : holds g) :
    ∀ s, (available s ∨ s = g) → holds s := by
  rintro s (h | rfl)
  · exact sound s h
  · exact hg
end Proof
end Presence
