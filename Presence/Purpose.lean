import Presence.Revision

/-!
# Which purpose could explain an action?

Cases are competing deterministic rules. An experiment has a Boolean
readout that is stable across the finite interview. The target is a
Boolean question about the rule. We allow arbitrary adaptive branching.
-/
set_option autoImplicit false
namespace Presence.Purpose
open Inquiry Revision

inductive Plan (I : Type) where
  | answer (bit : Bool)
  | ask (test : I) (yes no : Plan I)

variable {I W : Type} (see : I → Question W)

private def prepend (i : I) (rest : List I × Bool) := (i :: rest.1, rest.2)

/-- Record the actual questions on this path and the verdict. -/
def run (w : W) : Plan I → List I × Bool
  | .answer bit => ([], bit)
  | .ask test yes no =>
    prepend test (if see test w then run w yes else run w no)

def Correct (p : Plan I) (q : Question W) := ∀ w, (run see w p).2 = q w

/-- If another case matches only the answers actually used here, even
    adaptive follow-up questions cannot separate it on this path. -/
theorem same_path (p : Plan I) (x y : W)
    (agree : ∀ i ∈ (run see x p).1, see i x = see i y) :
    run see x p = run see y p := by
  induction p with
  | answer => rfl
  | ask i yes no ihYes ihNo =>
    have e := agree i List.mem_cons_self
    have tail : ∀ j ∈ (if see i x then run see x yes else run see x no).1,
        see j x = see j y := fun j h => agree j (List.mem_cons_of_mem i h)
    change prepend i (if see i x then run see x yes else run see x no) =
      prepend i (if see i y then run see y yes else run see y no)
    rw [← e]
    cases hx : see i x
    · rw [hx] at tail
      exact congrArg (prepend i) (ihNo tail)
    · rw [hx] at tail
      exact congrArg (prepend i) (ihYes tail)

private theorem compareAnswers (x y : W) (xs : List I) :
    (∀ i ∈ xs, see i x = see i y) ∨ ∃ i ∈ xs, see i x ≠ see i y := by
  induction xs with
  | nil => exact .inl (fun _ h => nomatch h)
  | cons i is ih =>
    cases decEq (see i x) (see i y) with
    | isFalse diff => exact .inr ⟨i, .head _, diff⟩
    | isTrue eq =>
      rcases ih with all | ⟨j, used, diff⟩
      · left
        intro j used
        cases used with
        | head => exact eq
        | tail _ rest => exact all j rest
      · exact .inr ⟨j, .tail _ used, diff⟩

/-- The recorded path contains a test that rules out each rival
    requiring the opposite verdict. Only answers need decidable equality. -/
theorem separating_test {p : Plan I} {q : Question W} (ok : Correct see p q)
    (x y : W) (different : q x ≠ q y) :
    ∃ i ∈ (run see x p).1, see i x ≠ see i y := by
  rcases compareAnswers see x y (run see x p).1 with agree | found
  · have eq := same_path see p x y agree
    exact False.elim (different ((ok x).symm.trans ((congrArg Prod.snd eq).trans (ok y))))
  · exact found

/-- A rival with just one distinguishing test forces that question
    on this specific path, in any correct plan. -/
theorem forced {p : Plan I} {q : Question W} (ok : Correct see p q)
    (x y : W) (i : I) (different : q x ≠ q y)
    (only : ∀ j, see j x ≠ see j y → j = i) : i ∈ (run see x p).1 := by
  obtain ⟨j, used, diff⟩ := separating_test see ok x y different
  exact (only j diff) ▸ used

/-- A pair agreeing on every possible experiment defeats all finite
    plans, even those that may choose the next question adaptively. -/
theorem indistinguishable {q : Question W} (x y : W) (different : q x ≠ q y)
    (equal : ∀ i, see i x = see i y) : ¬ ∃ p, Correct see p q := by
  rintro ⟨p, ok⟩
  obtain ⟨i, _, diff⟩ := separating_test see ok x y different
  exact diff (equal i)

namespace Fan
/-- A controller aims to cool the room, follow a warning lamp or follow
    the schedule. Each purpose is assumed to implement one specific rule. -/
inductive Rule where
  | cool | lamp | timer

inductive Trial where
  | idle | busy | overtime | falseAlarm
  deriving DecidableEq

/-- Ordinarily all three inputs move together. Overtime holds the room
    hot with its lamp lit after hours. A false alarm lights only the lamp. -/
def fan : Trial → Question Rule
  | .idle, _ => false
  | .busy, _ => true
  | .overtime, .timer => false
  | .overtime, _ => true
  | .falseAlarm, .lamp => true
  | .falseAlarm, _ => false

def cooling : Question Rule
  | .cool => true
  | _ => false

theorem ordinary_ambiguous :
    ¬ Resolves (keep (fan .idle) (fan .busy)) cooling :=
  fun h => Bool.false_ne_true ((resolves_iff _ _).mp h .timer .cool rfl)

def diagnose : Plan Trial :=
  .ask .overtime (.ask .falseAlarm (.answer false) (.answer true)) (.answer false)

theorem diagnose_correct : Correct fan diagnose cooling := by
  intro w
  cases w <;> rfl

/-- On the cooling path two distinct experiments are necessary. -/
theorem both_needed {p : Plan Trial} (ok : Correct fan p cooling) :
    Trial.overtime ∈ (run fan .cool p).1 ∧ Trial.falseAlarm ∈ (run fan .cool p).1 := by
  constructor
  · apply forced fan ok .cool .timer .overtime (Ne.symm Bool.false_ne_true)
    intro j
    cases j <;> decide
  · apply forced fan ok .cool .lamp .falseAlarm (Ne.symm Bool.false_ne_true)
    intro j
    cases j <;> decide

/-- A fourth rule follows humidity instead. All original trials have
    high humidity exactly when the room is hot. -/
def humidFan (t : Trial) : Question (Option Rule)
  | none => fan t .cool
  | some r => fan t r

def reallyCooling : Question (Option Rule)
  | none => false
  | some r => cooling r

theorem humidity_obstruction : ¬ ∃ p, Correct humidFan p reallyCooling :=
  indistinguishable humidFan none (some .cool) Bool.false_ne_true (fun _ => rfl)

/-- One new intervention keeps all busy inputs on except humidity.
    Under the specified controls this removes the remaining ambiguity. -/
def dryBusy : Question (Option Rule)
  | none => false
  | some _ => true

theorem dry_repair :
    Resolves (keep (fun w => (run humidFan w diagnose).2) dryBusy) reallyCooling := by
  apply (resolves_iff _ _).mpr
  intro x y
  cases x with
  | none =>
    cases y with
    | none => exact fun _ => rfl
    | some r => exact fun e => False.elim (Bool.false_ne_true (congrArg Prod.snd e))
  | some r =>
    cases y with
    | none => exact fun e => False.elim (Bool.false_ne_true (congrArg Prod.snd e.symm))
    | some s =>
      intro e
      have agrees : ∀ a, (run humidFan (some a) diagnose).2 = reallyCooling (some a) := by
        intro a
        cases a <;> rfl
      exact (agrees r).symm.trans ((congrArg Prod.fst e).trans (agrees s))

end Fan
end Presence.Purpose
