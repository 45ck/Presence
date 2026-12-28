import Presence.Diagonal

/-!
# What if combining only groups occurrences?

Associativity says that the placement of parentheses makes no difference.
We test it as an optional condition on the operation *on qualities*.
-/
set_option autoImplicit false
namespace Presence.Grouping
open Gates FromExperience

variable {Q : Type} (op : Q → Q → Q)

def Regroups : Prop := ∀ a b c, op (op a b) c = op a (op b c)

/-- If four copies of x give x, three copies form an idempotent.
    With associative grouping, six copies reduce to three by contracting
    a block of four. No commutativity or finiteness is used. -/
theorem triple_is_fixed (assoc : Regroups op) (x : Q)
    (four : op (op x x) (op x x) = x) :
    let triple := op (op x x) x
    op triple triple = triple := by
  let two := op x x
  let three := op two x
  have rotate : op x two = op two x := (assoc x x x).symm
  have five : op three two = two := calc
    op (op two x) two = op two (op x two) := assoc two x two
    _ = op two (op two x) := congrArg (op two) rotate
    _ = op (op two two) x := (assoc two two x).symm
    _ = op x x := congrArg (fun y => op y x) four
  exact (assoc three two x).symm.trans (congrArg (fun y => op y x) five)

/-- On any inhabited type, self-combination cannot implement a
    fixed-point-free involution if the operation is associative. -/
theorem opposite_precludes_regrouping (seed : Q) (opp : Q → Q)
    (undo : ∀ x, opp (opp x) = x) (moves : ∀ x, opp x ≠ x)
    (diagonal : ∀ x, op x x = opp x) : ¬ Regroups op := by
  intro assoc
  have four : op (op seed seed) (op seed seed) = seed := by
    rw [diagonal (op seed seed), diagonal seed, undo]
  let t := op (op seed seed) seed
  exact moves t ((diagonal t).symm.trans (triple_is_fixed op assoc seed four))

theorem flip_precludes_regrouping (g : Gate) (h : Flips g) : ¬ Regroups g :=
  opposite_precludes_regrouping g false Bool.not (by decide) (by decide) h

/-- The converse fails. The arrow operation is nonassociative, yet
    both self-combinations return true. -/
theorem nonassociative_without_flip :
    let arrow : Gate := fun a b => (!a) || b
    ¬Regroups arrow ∧ ¬Flips arrow := by
  dsimp only
  unfold Regroups Flips
  decide

end Presence.Grouping
