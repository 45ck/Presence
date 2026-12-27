import Presence.Orientation

/-!
# Stronger tests for a genuine combination

Can both inputs matter? Must the output already be present? These are
two separate possible requirements. Neither is assumed of experience.
-/
set_option autoImplicit false
namespace Presence.Intrinsic
open FromExperience Gates

/-- Each input can change the answer while the other is held fixed.
    The two witnessing settings may differ. -/
def UsesBoth (g : Gate) : Prop :=
  (∃ y, g false y ≠ g true y) ∧ (∃ x, g x false ≠ g x true)

/-- On two values, flipping equal pairs plus genuine dependence on both
    inputs implies the order law. An unequal pair of off-diagonal outputs
    would leave only a negated projection. -/
theorem universal_iff_flips_and_uses_both (g : Gate) :
    Universal g ↔ Flips g ∧ UsesBoth g := by
  constructor
  · intro u
    obtain ⟨m, rfl⟩ := (universal_iff_marked g).mp u
    unfold Flips UsesBoth
    cases m <;> decide
  · rintro ⟨flip, ⟨y, hy⟩, ⟨x, hx⟩⟩
    apply (universal_iff_two_laws g).mpr
    refine ⟨flip, ?_⟩
    have ff := flip false
    have tt := flip true
    have equal : g false true = g true false := by
      cases a : g false true <;> cases b : g true false
      · rfl
      · cases y <;> simp_all
      · cases x <;> simp_all
      · rfl
    intro a b
    cases a <;> cases b <;> first | rfl | exact equal | exact equal.symm

/-- Use exactly the same mixed-pair choice as the universal gate, but
    keep repeated values. The two choices of m give AND and OR. -/
def retain (m : Bool) : Gate := fun a b => if a = b then a else m

theorem retain_renames (m a b : Bool) :
    retain (!m) (!a) (!b) = !(retain m a b) := by
  cases m <;> cases a <;> cases b <;> rfl

theorem same_anchor_opposite_diagonals (m : Bool) :
    Universal (marked m) ∧
    UsesBoth (retain m) ∧ OrderFree (retain m) ∧
    (∀ a b, a ≠ b → marked m a b = m ∧ retain m a b = m) ∧
    (∀ a, marked m a a = !a ∧ retain m a a = a) ∧
    ¬ Universal (retain m) := by
  refine ⟨marked_universal m, ?_, ?_, ?_, ?_, fixed_obstruction false rfl⟩
  · unfold UsesBoth
    cases m <;> decide
  · unfold OrderFree
    cases m <;> decide
  · cases m <;> decide
  · cases m <;> decide

/-- A single alternative for the whole class, using the same count
    convention as byCount. -/
def keepByCount (xs : Record) : Gate := retain (heavier xs)

theorem keep_respects : Respects keepByCount := by
  constructor
  · intro xs ys h a b
    unfold keepByCount
    rw [heavier_perm h]
  · intro xs h a b
    unfold keepByCount
    rw [heavier_exchange h]
    exact retain_renames _ _ _

/-- Even with a fixed choice of side and two relevant inputs, order
    independence is optional. The directed rule asks whether the left
    input is the selected side and the right one is not. -/
def directed (m : Bool) : Gate :=
  fun a b => if a = m ∧ b ≠ m then m else !m

theorem directed_renames (m a b : Bool) :
    directed (!m) (!a) (!b) = !(directed m a b) := by
  cases m <;> cases a <;> cases b <;> rfl

theorem directed_counterexample (m : Bool) :
    UsesBoth (directed m) ∧ ¬OrderFree (directed m) ∧ ¬Flips (directed m) := by
  unfold UsesBoth OrderFree Flips
  cases m <;> decide

/-- Requiring outputs to be among the qualities present is a different
    proposal. Flipping then makes each occupied index contain both values. -/
theorem observed_flip_fixed {I : Type} (e : Trace I Bool) (g : Gate)
    (observed : Observed e g) (flip : Flips g) : rename e = e := by
  have all := (observed_flip_iff e g flip).mp observed
  cases e with
  | mk atI =>
    unfold rename
    congr 1
    funext i q
    apply propext
    constructor
    · intro h
      have other := all i (!q) h
      change atI i (!(!q)) at other
      simpa using other
    · exact all i q

/-- No finiteness, multiplicity comparison or reordering premise is
    needed here. The output constraint forces a tie if the gate flips.
    Label neutrality then rules out the second law. -/
theorem observed_neutral_impossible {I : Type} {C : Trace I Bool → Prop}
    {read : Trace I Bool → Gate} {e : Trace I Bool} (inClass : C e)
    (neutral : NeutralOn C read) (observed : Observed e (read e)) :
    ¬ Universal (read e) := by
  intro u
  obtain ⟨flip, order⟩ := (universal_iff_two_laws _).mp u
  have fixed := observed_flip_fixed e _ observed flip
  exact fixed_record_obstruction neutral inClass fixed order

end Presence.Intrinsic
