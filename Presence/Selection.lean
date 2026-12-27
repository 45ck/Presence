import Presence.FromExperience

/-!
# Can a rule use the entire experience to choose a gate?

Renaming both values should rename the result if the names themselves carry
no information. This condition is explicit. It is different from swapping the
two input positions. The examples use only transparent finite readouts.
-/
set_option autoImplicit false
namespace Presence.FromExperience
open Gates

variable {I : Type}

def rename (e : Trace I Bool) : Trace I Bool := ⟨fun i x => e.atIndex i (!x)⟩

/-- No logic about names is derived from experience. This definition says
    exactly what it costs to treat them as interchangeable labels. -/
def NeutralOn (C : Trace I Bool → Prop) (read : Trace I Bool → Gate) :=
  ∀ e, C e → ∀ a b, read (rename e) (!a) (!b) = !(read e a b)

def PicksSide (C : Trace I Bool → Prop) (pick : Trace I Bool → Bool) :=
  ∀ e, C e → pick (rename e) = !(pick e)

/-- Position symmetry alone is enough to extract a tie-break from
    a label-neutral readout. Use the mixed pair. -/
theorem order_free_picks {C : Trace I Bool → Prop} {read : Trace I Bool → Gate}
    (h : NeutralOn C read) (order : ∀ e, C e → OrderFree (read e)) :
    PicksSide C (fun e => read e false true) := by
  intro e he
  exact (h e he true false).trans (congrArg Bool.not (order e he true false))

/-- A label-neutral family of universal gates exists exactly when a side
    can be selected compatibly with relabelling. No preferred label is
    supplied to the selection problem. -/
theorem neutral_universal_iff (C : Trace I Bool → Prop) :
    (∃ read, NeutralOn C read ∧ (∀ e, C e → Universal (read e))) ↔
    ∃ pick, PicksSide C pick := by
  constructor
  · rintro ⟨read, h, u⟩
    exact ⟨_, order_free_picks h (fun e he =>
      ((universal_iff_two_laws _).mp (u e he)).2)⟩
  · rintro ⟨pick, h⟩
    refine ⟨fun e => marked (pick e), ?_, fun e _ => marked_universal _⟩
    intro e he a b
    change marked (pick (rename e)) (!a) (!b) = !(marked (pick e) a b)
    rw [h e he]
    exact marked_swap _ _ _

/-- Stronger than the impossibility of universality. Even the second law
    alone fails on a fixed point of label exchange. -/
theorem fixed_record_obstruction {C : Trace I Bool → Prop}
    {read : Trace I Bool → Gate} (h : NeutralOn C read)
    {e : Trace I Bool} (he : C e) (fixed : rename e = e) :
    ¬ OrderFree (read e) := by
  intro order
  have mixed := h e he true false
  rw [fixed, order true false] at mixed
  change read e false true = !(read e false true) at mixed
  cases v : read e false true <;> rw [v] at mixed <;> contradiction

theorem no_neutral_rule_on_rich_traces :
    ¬ ∃ read, NeutralOn (fun e : Trace Bool Bool => e.Profile true true true) read ∧
      (∀ e, e.Profile true true true → Universal (read e)) := by
  rintro ⟨read, h, u⟩
  exact fixed_record_obstruction h (e := full) full_profile rfl
    (((universal_iff_two_laws _).mp (u full full_profile)).2)

/-! ## A constructive test with a finite ordered record

Each entry has two presence bits, first for 0 and second for 1. Order,
readable membership and the decision to use the first asymmetric entry
are explicit additions to the general trace model.
-/
abbrev Record := List (Bool × Bool)

def exchange (xs : Record) : Record := xs.map Prod.swap

def firstSolo : Record → Option Bool
  | [] => none
  | (a,b) :: xs => if a = b then firstSolo xs else some b

theorem solo_renames (xs : Record) :
    firstSolo (exchange xs) = (firstSolo xs).map Bool.not := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    cases a <;> cases b <;> first | exact ih | rfl

theorem no_solo_fixed (xs : Record) (h : firstSolo xs = none) :
    exchange xs = xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    by_cases same : a = b
    · subst b
      exact congrArg (List.cons (a,a)) (ih (by simpa [firstSolo] using h))
    · simp [firstSolo, same] at h

/-- The default on a tied record is arbitrary. We claim neutrality only
    when an anchor actually exists. -/
def fromRecord (xs : Record) : Gate := marked ((firstSolo xs).getD false)

theorem from_record_neutral {xs : Record} {m : Bool} (h : firstSolo xs = some m)
    (a b : Bool) : fromRecord (exchange xs) (!a) (!b) = !(fromRecord xs a b) := by
  unfold fromRecord
  rw [solo_renames, h]
  exact marked_swap m a b

/-- Exact test for a record and its relabelling. Crucially, the same
    function fromRecord works for every record that passes the test. -/
theorem finite_selection_iff (xs : Record) :
    (∃ read : Record → Gate, Universal (read xs) ∧
      (∀ a b, read (exchange xs) (!a) (!b) = !(read xs a b))) ↔
    ∃ m, firstSolo xs = some m := by
  constructor
  · rintro ⟨read, univ, neutral⟩
    cases h : firstSolo xs with
    | some m => exact ⟨m, rfl⟩
    | none =>
      rw [no_solo_fixed xs h] at neutral
      exact (swap_obstruction neutral univ).elim
  · rintro ⟨m,h⟩
    exact ⟨fromRecord, marked_universal _, from_record_neutral h⟩

end Presence.FromExperience
