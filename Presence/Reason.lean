import Init

/-!
# Observations and permission to infer

Separate a recorded claim, a rule connecting claims, and a truth assignment.
A derivation here is a finite chain of single-premise moves. The metalogic
used to study that small calculus is Lean's.
-/
set_option autoImplicit false
namespace Presence.Reason

variable {Claim : Type}

inductive Derives (given : Claim → Prop) (move : Claim → Claim → Prop) :
    Claim → Prop where
  | observe {p} : given p → Derives given move p
  | infer {p q} : Derives given move p → move p q → Derives given move q

theorem no_moves (given : Claim → Prop) (p : Claim) :
    Derives given (fun _ _ => False) p ↔ given p := by
  constructor
  · intro d
    cases d with
    | observe h => exact h
    | infer _ h => contradiction
  · exact Derives.observe

def Preserves (truth : Claim → Prop) (move : Claim → Claim → Prop) :=
  ∀ p q, move p q → truth p → truth q

theorem sound {given : Claim → Prop} {move : Claim → Claim → Prop}
    {truth : Claim → Prop} (observations : ∀ p, given p → truth p)
    (valid : Preserves truth move) {p : Claim} (d : Derives given move p) :
    truth p := by
  induction d with
  | observe h => exact observations _ h
  | infer _ rule ih => exact valid _ _ rule ih

/-- A step can occur in a derivation and fail to preserve even the truth
    of its premise. Using the step supplies no general soundness proof. -/
theorem use_without_validity :
    ∃ (given truth : Bool → Prop) (move : Bool → Bool → Prop),
      (∀ p, given p → truth p) ∧ Derives given move false ∧
      ¬truth false ∧ ¬Preserves truth move := by
  refine ⟨fun p => p = true, fun p => p = true, fun p q => p = true ∧ q = false,
    fun _ h => h, .infer (.observe (p := true) rfl) ⟨rfl, rfl⟩,
    Bool.false_ne_true, ?_⟩
  exact fun valid => Bool.false_ne_true (valid true false ⟨rfl, rfl⟩ rfl)

/-- A small positive example. Give the compound observation first and
    license just its projections. -/
inductive Report where
  | experiencing
  | doubting
  | consciouslyDoubting

open Report

def holds (e d : Prop) : Report → Prop
  | experiencing => e
  | doubting => d
  | consciouslyDoubting => e ∧ d

inductive Project : Report → Report → Prop where
  | conscious : Project consciouslyDoubting experiencing
  | doubt : Project consciouslyDoubting doubting

theorem projection_valid (e d : Prop) : Preserves (holds e d) Project := by
  intro _ _ step
  cases step with
  | conscious => exact And.left
  | doubt => exact And.right

theorem projection_changes_reach :
    let datum := fun p => p = consciouslyDoubting
    Derives datum Project experiencing ∧
    ¬Derives datum (fun _ _ => False) experiencing := by
  refine ⟨.infer (.observe rfl) .conscious, ?_⟩
  intro d
  have bad : experiencing = consciouslyDoubting :=
    (no_moves (fun p => p = consciouslyDoubting) experiencing).mp d
  cases bad

end Presence.Reason
