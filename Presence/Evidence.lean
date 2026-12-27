import Presence.FromExperience

/-!
# What if outputs are observed too?

A reading gives the result of a fixed deterministic operation on an ordered
pair. An untested pair has no entry. This is more evidence than a trace of
qualities, and the four cells have no assumed dependencies.
-/
set_option autoImplicit false
namespace Presence.Evidence
open Gates FromExperience

abbrev DataTable := Bool → Bool → Option Bool

def Fits (t : DataTable) (g : Gate) :=
  ∀ a b v, t a b = some v → g a b = v

def Forces (t : DataTable) (law : Gate → Prop) :=
  ∀ g, Fits t g → law g

def fill (t : DataTable) (defaultGate : Gate) : Gate :=
  fun a b => (t a b).getD (defaultGate a b)

theorem fill_fits (t : DataTable) (g : Gate) : Fits t (fill t g) := by
  intro a b v h
  simp [fill, h]

theorem forces_flip_iff (t : DataTable) :
    Forces t Flips ↔ t false false = some true ∧ t true true = some false := by
  constructor
  · intro h
    have read := h _ (fill_fits t (fun a _ => a))
    have ff := read false
    have tt := read true
    constructor
    · cases e : t false false <;> simp_all [fill]
    · cases e : t true true <;> simp_all [fill]
  · rintro ⟨ff,tt⟩ g fits x
    cases x
    · exact fits _ _ _ ff
    · exact fits _ _ _ tt

theorem forces_order_iff (t : DataTable) :
    Forces t OrderFree ↔ ∃ v, t false true = some v ∧ t true false = some v := by
  constructor
  · intro h
    have fst := h _ (fill_fits t (fun a _ => a)) false true
    have snd := h _ (fill_fits t (fun _ b => b)) false true
    cases ha : t false true <;> cases hb : t true false <;>
      simp_all [fill]
  · rintro ⟨v,ft,tf⟩ g fits x y
    have mixed := (fits _ _ _ ft).trans (fits _ _ _ tf).symm
    cases x <;> cases y <;> first | rfl | exact mixed | exact mixed.symm

theorem forces_universal_iff (t : DataTable) :
    Forces t Universal ↔
      t false false = some true ∧ t true true = some false ∧
      ∃ v, t false true = some v ∧ t true false = some v := by
  constructor
  · intro h
    have flip : Forces t Flips :=
      fun g fits => ((universal_iff_two_laws g).mp (h g fits)).1
    have order : Forces t OrderFree :=
      fun g fits => ((universal_iff_two_laws g).mp (h g fits)).2
    obtain ⟨ff,tt⟩ := (forces_flip_iff t).mp flip
    exact ⟨ff,tt,(forces_order_iff t).mp order⟩
  · rintro ⟨ff,tt,mixed⟩ g fits
    exact (universal_iff_two_laws g).mpr
      ⟨(forces_flip_iff t).mpr ⟨ff,tt⟩ g fits, (forces_order_iff t).mpr mixed g fits⟩

/-- One omitted row, whichever one it is, leaves a nonuniversal completion. -/
theorem missing_row (t : DataTable) (a b : Bool) (missing : t a b = none) :
    ¬Forces t Universal := by
  intro h
  obtain ⟨ff,tt,v,ft,tf⟩ := (forces_universal_iff t).mp h
  cases a <;> cases b <;> simp_all

end Presence.Evidence
