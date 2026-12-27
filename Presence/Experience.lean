import Init

/-!
# What is in a trace?

An observation records a quality at an index. Indices need no order.
"Again" means two distinct occurrences of the same quality. Identifying
qualities across indices is already part of this representation.
-/
set_option autoImplicit false
namespace Presence

structure Trace (Index Quality : Type) where
  atIndex : Index → Quality → Prop

namespace Trace
variable {I Q : Type} (e : Trace I Q)

def Present := ∃ i q, e.atIndex i q

def Distinction := ∃ i j a b, e.atIndex i a ∧ e.atIndex j b ∧ a ≠ b

def Repetition := ∃ i j q, e.atIndex i q ∧ e.atIndex j q ∧ i ≠ j

/-- Two different qualities at one index. This is weaker than a rule
    for assigning an output to every possible pair. -/
def Together := ∃ i a b, e.atIndex i a ∧ e.atIndex i b ∧ a ≠ b

theorem together_implies_distinction (h : e.Together) : e.Distinction := by
  obtain ⟨i, a, b, ha, hb, hne⟩ := h
  exact ⟨i, i, a, b, ha, hb, hne⟩

theorem distinction_implies_presence (h : e.Distinction) : e.Present := by
  obtain ⟨i, _, a, _, ha, _, _⟩ := h
  exact ⟨i, a, ha⟩

theorem repetition_implies_presence (h : e.Repetition) : e.Present := by
  obtain ⟨i, _, a, ha, _, _⟩ := h
  exact ⟨i, a, ha⟩

/-- A single occurrence. Index and quality are separate roles even though
    each has only one possible value. -/
def single : Trace Unit Unit := ⟨fun _ _ => True⟩

theorem one_occurrence : single.Present ∧ ¬single.Distinction ∧
    ¬single.Repetition ∧ ¬single.Together := by
  simp [Present, Distinction, Repetition, Together, single]

theorem no_intrinsic_requirement :
    (¬ ∀ (I Q : Type) (t : Trace I Q), t.Present → t.Distinction) ∧
    (¬ ∀ (I Q : Type) (t : Trace I Q), t.Present → t.Repetition) ∧
    (¬ ∀ (I Q : Type) (t : Trace I Q), t.Present → t.Together) := by
  obtain ⟨p,d,r,c⟩ := one_occurrence
  exact ⟨fun f => d (f _ _ single p), fun f => r (f _ _ single p),
    fun f => c (f _ _ single p)⟩

/-- Index 0 always has the first quality. The second can occur there
    or on its own at index 2. Index 1 can repeat the first. -/
inductive Entry (d r c : Bool) : Fin 3 → Bool → Prop where
  | first : Entry d r c 0 false
  | again : r = true → Entry d r c 1 false
  | apart : d = true → c = false → Entry d r c 2 true
  | beside : c = true → Entry d r c 0 true

def sample (d r c : Bool) : Trace (Fin 3) Bool := ⟨Entry d r c⟩

def Profile (d r c : Bool) :=
  e.Present ∧ (e.Distinction ↔ d = true) ∧
    (e.Repetition ↔ r = true) ∧ (e.Together ↔ c = true)

theorem sample_profile : ∀ d r c : Bool, (c = true → d = true) →
    (sample d r c).Profile d r c := by
  intro d r c h
  refine ⟨⟨0, false, Entry.first⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨i, j, a, b, ha, hb, ne⟩
    cases ha <;> cases hb <;> simp_all
  · intro hd
    cases c with
    | false => exact ⟨0, 2, false, true, Entry.first, Entry.apart hd rfl, by decide⟩
    | true => exact ⟨0, 0, false, true, Entry.first, Entry.beside rfl, by decide⟩
  · rintro ⟨i, j, q, hi, hj, ne⟩
    cases hi <;> cases hj <;> simp_all
  · exact fun hr => ⟨0, 1, false, Entry.first, Entry.again hr, by decide⟩
  · rintro ⟨i, a, b, ha, hb, ne⟩
    cases ha <;> cases hb <;> simp_all
  · exact fun hc => ⟨0, false, true, Entry.first, Entry.beside hc, by decide⟩

/-- Exact classification. For an otherwise unrestricted trace, the only
    constraint on the three flags is that co-occurrence implies contrast. -/
theorem profiles (d r c : Bool) :
    (∃ (I Q : Type) (t : Trace I Q), t.Profile d r c) ↔
    (c = true → d = true) := by
  constructor
  · rintro ⟨_, _, t, _, hd, _, hc⟩ h
    exact hd.mp (t.together_implies_distinction (hc.mpr h))
  · exact fun h => ⟨_, _, sample d r c, sample_profile d r c h⟩

end Trace
end Presence
