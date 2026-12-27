import Presence.Boundary

/-!
# Can a record force the two laws?

Separate three questions. Does a record require a law of an unspecified
output rule? What if the rule must return something observed? Can a rule be
chosen from the entire record in a way that respects renaming its values?
-/
set_option autoImplicit false
namespace Presence.FromExperience
open Gates

def Flips (g : Gate) := ∀ x, g x x = !x
def OrderFree (g : Gate) := ∀ x y, g x y = g y x

variable {I : Type}

/-- Without a link between record and operation, accepting a record
    cannot restrict which laws a gate obeys. The witness prevents vacuity. -/
theorem trace_only (evidence : Trace I Bool → Prop)
    (realised : ∃ e, evidence e) (law : Gate → Prop) :
    (∀ e, evidence e → ∀ g, law g) ↔ ∀ g, law g := by
  obtain ⟨e, h⟩ := realised
  exact ⟨fun all => all e h, fun all _ _ => all⟩

/-- Even require every result to appear alongside its two inputs. -/
def Observed (e : Trace I Bool) (g : Gate) :=
  ∀ i x y, e.atIndex i x → e.atIndex i y → e.atIndex i (g x y)

def BothAvailable (e : Trace I Bool) :=
  ∀ i x, e.atIndex i x → e.atIndex i (!x)

/-- The flip law can even be incompatible with the proposed link.
    A repeated input at an index forces its opposite to be present there. -/
theorem observed_flip_iff (e : Trace I Bool) (g : Gate) (flip : Flips g) :
    Observed e g ↔ BothAvailable e := by
  constructor
  · intro h i x hx
    rw [← flip x]
    exact h i x x hx hx
  · intro h i x y hx _
    have other := h i x hx
    cases val : g x y <;> cases x <;> first | exact hx | exact other

/-- Every record permits a readout violating each law.
    Projection returns an actual input, even under the observation constraint. -/
theorem projection_counterexample (e : Trace I Bool) :
    ∃ g, Observed e g ∧ ¬Flips g ∧ ¬OrderFree g := by
  refine ⟨fun x _ => x, fun _ _ _ hx _ => hx, ?_, ?_⟩
  · exact fun h => Bool.false_ne_true (h false)
  · exact fun h => Bool.false_ne_true (h false true)

/-- Each of two occasions contains both qualities. -/
def full : Trace Bool Bool := ⟨fun _ _ => True⟩

theorem full_profile : full.Profile true true true := by
  have together : full.Together := ⟨false, false, true, trivial, trivial, by decide⟩
  have repeats : full.Repetition := ⟨false, true, false, trivial, trivial, by decide⟩
  exact ⟨⟨false, false, trivial⟩,
    iff_of_true (full.together_implies_distinction together) rfl,
    iff_of_true repeats rfl, iff_of_true together rfl⟩

/-- Four combinations of the two laws, all on one fixed record, even
    requiring the result to be present. -/
theorem all_four (f s : Bool) :
    ∃ g, Observed full g ∧ (Flips g ↔ f = true) ∧ (OrderFree g ↔ s = true) := by
  cases f <;> cases s
  · exact ⟨fun x _ => x, fun _ _ _ _ _ => trivial, by unfold Flips; decide,
      by unfold OrderFree; decide⟩
  · exact ⟨fun x y => x && y, fun _ _ _ _ _ => trivial, by unfold Flips; decide,
      by unfold OrderFree; decide⟩
  · exact ⟨fun x _ => !x, fun _ _ _ _ _ => trivial, by unfold Flips; decide,
      by unfold OrderFree; decide⟩
  · exact ⟨nandGate, fun _ _ _ _ _ => trivial, by unfold Flips; decide,
      by unfold OrderFree; decide⟩

/-- Represent each pair by which values occur. Input positions are erased. -/
def support (a b : Bool) : Bool → Prop := fun v => v = a ∨ v = b

def ReadsSupport (g : Gate) :=
  ∀ a b c d, (∀ v, support a b v ↔ support c d v) → g a b = g c d

theorem support_iff_orderFree (g : Gate) : ReadsSupport g ↔ OrderFree g := by
  constructor
  · intro h a b
    exact h a b b a (fun _ => or_comm)
  · intro h a b c d hs
    have ha := (hs a).mp (Or.inl rfl)
    have hb := (hs b).mp (Or.inr rfl)
    have hc := (hs c).mpr (Or.inl rfl)
    have hd := (hs d).mpr (Or.inr rfl)
    unfold support at ha hb hc hd
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact h _ _ | simp_all [OrderFree]

/-- A different commitment: whenever either value is absent, choose a
    value outside the supplied pair. Mixed pairs impose no restriction. -/
def SelectAbsent (g : Gate) :=
  ∀ a b, (∃ v, ¬support a b v) → ¬support a b (g a b)

theorem absent_iff_flips (g : Gate) : SelectAbsent g ↔ Flips g := by
  constructor
  · intro h x
    have diff : g x x ≠ x :=
      fun eq => h x x ⟨!x, by cases x <;> simp [support]⟩ (Or.inl eq)
    cases val : g x x <;> cases x <;> simp_all
  · rintro h a b ⟨v, missing⟩
    cases a <;> cases b <;> cases v <;> simp_all [support, Flips]

theorem universal_iff_choices (g : Gate) :
    Universal g ↔ ReadsSupport g ∧ SelectAbsent g := by
  rw [support_iff_orderFree, absent_iff_flips, and_comm]
  exact universal_iff_two_laws g

end Presence.FromExperience
