import Presence.History
import Presence.Diagonal

/-!
# When can an observed return establish a law?

First ask what can be inferred about an ordered stream. Then add the
distinct premise that each transition is one use of self-combination.
-/
set_option autoImplicit false
namespace Presence.Dynamics
open History Gates FromExperience Diagonal Intrinsic

/-- Equal observed values always have equal successors along the stream.
    This constrains all occasions, including those yet to be observed. -/
def SameSuccessor {Q : Type} (s : Nat → Q) : Prop :=
  ∀ i j, s i = s j → s (i + 1) = s (j + 1)

/-- Once a value succeeds itself, it persists under this condition. -/
theorem constant_after_repeat {Q : Type} {s : Nat → Q} (rule : SameSuccessor s)
    {i : Nat} (same : s i = s (i + 1)) {j : Nat} (later : i ≤ j) : s j = s i := by
  induction later with
  | refl => rfl
  | step _ ih => exact (rule _ i ih).trans same.symm

def Alternates (s : Nat → Bool) : Prop := ∀ n, s (n + 1) = !(s n)

private theorem covers : ∀ a b : Bool, a ≠ b → ∀ x, x = a ∨ x = b := by decide
private theorem other : ∀ a b : Bool, a ≠ b ↔ b = (!a) := by decide

/-- A return at *any* later time suffices. After A goes to B, a second
    B would trap the stream at B. Only A remains. Both successors are
    then known, including at every other occurrence of either value. -/
theorem return_iff_alternates {s : Nat → Bool} (rule : SameSuccessor s) :
    Returns s ↔ Alternates s := by
  constructor
  · rintro ⟨n, m, later, moved, back⟩ i
    have next : s (n + 1) ≠ s (n + 2) := by
      intro fixed
      exact moved (back.symm.trans (constant_after_repeat rule fixed (Nat.le_of_lt later)))
    apply (other _ _).mp
    intro fixed
    rcases covers _ _ moved (s i) with h | h
    · exact moved (h.symm.trans (fixed.trans (rule _ _ h)))
    · exact next (h.symm.trans (fixed.trans (rule _ _ h)))
  · intro alt
    refine ⟨0, 2, by decide, (other _ _).mpr (alt 0), ?_⟩
    exact (alt 1).trans ((congrArg Bool.not (alt 0)).trans
      ((show ∀ a : Bool, (!(!a)) = a by decide) _))

/-- The premise linking temporal succession to the operation under study.
    A record of values by itself does not assert this equation. -/
def Driven (s : Nat → Bool) (g : Gate) : Prop :=
  ∀ n, s (n + 1) = g (s n) (s n)

variable {s : Nat → Bool} {g : Gate}

theorem driven_same_successor (h : Driven s g) : SameSuccessor s := by
  intro i j eq
  exact (h i).trans ((congrArg (fun x => g x x) eq).trans (h j).symm)

theorem observed_change (h : Driven s g) (change : Changes s) : ChangesSome g := by
  obtain ⟨n, moved⟩ := change
  exact ⟨s n, fun fixed => moved ((h n).trans fixed).symm⟩

/-- Alternation visits both Boolean inputs, so it tests the whole
    diagonal. The two mixed rows remain unconstrained. -/
theorem alternates_iff_flips (h : Driven s g) : Alternates s ↔ Flips g := by
  constructor
  · intro alt x
    have row (i : Nat) : g (s i) (s i) = !(s i) := (h i).symm.trans (alt i)
    rcases covers _ _ ((other _ _).mpr (alt 0)) x with rfl | rfl
    · exact row 0
    · exact row 1
  · exact fun flip n => (h n).trans (flip (s n))

/-- A witnessed departure and later return is exactly the positive
    evidence for the two earlier tests under the stated transition rule. -/
theorem return_iff_tests (h : Driven s g) :
    Returns s ↔ Restores g ∧ ChangesSome g :=
  ((return_iff_alternates (driven_same_successor h)).trans
    (alternates_iff_flips h)).trans (flips_iff_restores_and_changes g)

theorem universal_iff_return_and_both (h : Driven s g) :
    Universal g ↔ Returns s ∧ UsesBoth g :=
  (universal_iff_flips_and_uses_both g).trans
    (and_congr ((return_iff_alternates (driven_same_successor h)).trans
      (alternates_iff_flips h)).symm Iff.rfl)

/-- The two operational tests cannot both fail. If neither repeated
    input changes, the identity already satisfies restoration. This is
    why restoration alone is weaker than an actual departure and return. -/
theorem changes_or_restores (g : Gate) : ChangesSome g ∨ Restores g := by
  have split : ∀ a b : Bool, (a ≠ false ∨ b ≠ true) ∨ (a = false ∧ b = true) := by
    decide
  rcases split (g false false) (g true true) with (ff | tt) | ⟨ff, tt⟩
  · exact .inl ⟨false, ff⟩
  · exact .inl ⟨true, tt⟩
  · apply Or.inr
    apply (restores_iff_separates g).mpr
    exact fun eq => Bool.false_ne_true (ff.symm.trans (eq.trans tt))

/-- Even an infinite observation of the same value, made under a fixed
    rule, can miss a change and a failure of restoration on the unvisited
    value. Both candidate operations use both inputs and ignore order. -/
theorem indistinguishable_constant_run :
    Driven (stay false) Bool.and ∧ Driven (stay false) Bool.xor ∧
    UsesBoth Bool.and ∧ OrderFree Bool.and ∧
    UsesBoth Bool.xor ∧ OrderFree Bool.xor ∧
    (¬ ChangesSome Bool.and ∧ Restores Bool.and) ∧
    (ChangesSome Bool.xor ∧ ¬ Restores Bool.xor) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  unfold UsesBoth OrderFree ChangesSome Restores
  decide

/-- A single change can also be followed by permanent settling. -/
theorem change_without_restoration :
    Driven (depart true false) Bool.xor ∧ Changes (depart true false) ∧
      ¬ Returns (depart true false) ∧ ¬ Restores Bool.xor := by
  refine ⟨?_, ⟨0, by decide⟩, depart_never_returns _ _, ?_⟩
  · intro n
    cases n <;> rfl
  · unfold Restores
    decide

/-- A full run of self-combinations never tests the mixed pairs. There
    is always a matching gate that completely ignores its second input. -/
theorem run_alone_cannot_force_universality (h : Driven s g) :
    ∃ k, Driven s k ∧ (∀ x, k x x = g x x) ∧ ¬ UsesBoth k ∧ ¬ Universal k := by
  let k : Gate := fun x _ => g x x
  have one : ¬ UsesBoth k := by
    rintro ⟨_, x, diff⟩
    exact diff rfl
  exact ⟨k, h, fun _ => rfl, one,
    fun u => one ((universal_iff_flips_and_uses_both k).mp u).2⟩

end Presence.Dynamics
