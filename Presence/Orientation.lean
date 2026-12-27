import Presence.Intrinsic

/-!
# Selecting a side versus forcing a law

Even under both symmetries, a rule can be built for *any* desired table
at a particular unbalanced record. This is a statement about possible
extensions, not the derivation of an intended response.
-/
set_option autoImplicit false
namespace Presence.Intrinsic
open FromExperience Gates

/-- Transport a gate by exchanging all three value labels together. -/
def transport (g : Gate) (m : Bool) : Gate :=
  if m then g else fun a b => !(g (!a) (!b))

theorem transport_swap (g : Gate) (m a b : Bool) :
    transport g (!m) (!a) (!b) = !(transport g m a b) := by
  cases m <;> simp [transport]

theorem transport_twice (g : Gate) (m a b : Bool) :
    transport (transport g m) m a b = g a b := by
  cases m <;> simp [transport]

/-- The same rule must respect permutations everywhere and renaming at
    every record with unequal solo counts, including the target record. -/
def Respects (read : Reader) :=
  IgnoresOrder read ∧ ∀ xs, Unbalanced xs → RenamesAt read xs

theorem counts_respect : Respects byCount :=
  ⟨byCount_ignores_order, fun _ h => byCount_renames h⟩

theorem any_table {xs : Record} (h : Unbalanced xs) (g : Gate) :
    ∃ read, Respects read ∧ RenamesAt read xs ∧ read xs = g := by
  let base := transport g (heavier xs)
  let read : Reader := fun ys => transport base (heavier ys)
  have p : IgnoresOrder read := by
    intro ys zs eq a b
    change transport base (heavier ys) a b = transport base (heavier zs) a b
    rw [heavier_perm eq]
  have r (ys : Record) (ne : Unbalanced ys) : RenamesAt read ys := by
    intro a b
    change transport base (heavier (exchange ys)) (!a) (!b) = !(transport base (heavier ys) a b)
    rw [heavier_exchange ne]
    exact transport_swap _ _ _ _
  refine ⟨read, ⟨p,r⟩, r xs h, ?_⟩
  funext a b
  exact transport_twice _ _ _ _

/-- A law is forced at such a record only if every Boolean gate obeys it. -/
theorem forced_iff_all {xs : Record} (h : Unbalanced xs) (law : Gate → Prop) :
    (∀ read, Respects read → law (read xs)) ↔ ∀ g, law g := by
  constructor
  · intro claim g
    obtain ⟨read, ok, _, eq⟩ := any_table h g
    rw [← eq]
    exact claim read ok
  · exact fun claim read _ => claim (read xs)

theorem neither_forced {xs : Record} (h : Unbalanced xs) :
    (¬∀ read, Respects read → Flips (read xs)) ∧
    (¬∀ read, Respects read → OrderFree (read xs)) := by
  rw [forced_iff_all h, forced_iff_all h]
  exact ⟨fun force => Bool.false_ne_true (force (fun x _ => x) false),
    fun force => Bool.false_ne_true (force (fun x _ => x) false true)⟩

/-- No record both admits a neutral, permutation-invariant reader at that
    record and forces every such reader to be universal. -/
theorem no_record_forces_both (xs : Record) :
    ¬ ((∃ read, IgnoresOrder read ∧ RenamesAt read xs) ∧
       (∀ read, IgnoresOrder read → RenamesAt read xs → Universal (read xs))) := by
  rintro ⟨⟨read, p, r⟩, force⟩
  have ne := (selection_iff xs).mp ⟨read,p,r,force read p r⟩
  obtain ⟨other, ok, mirror, eq⟩ := any_table ne (fun a _ => a)
  have u := force other ok.1 mirror
  rw [eq] at u
  exact fixed_obstruction false rfl u

/-- A tag that stays fixed under quality exchange, even with arbitrarily
    elaborate internal structure, does not break a tie. A tag referring to
    one of the qualities would change under exchange and is a different case. -/
theorem unchanged_background {B : Type} (read : B → Reader) (b : B)
    {xs : Record} (tied : List.Perm (exchange xs) xs)
    (p : IgnoresOrder (read b)) (r : RenamesAt (read b) xs) :
    ¬OrderFree (read b xs) :=
  fun c => order_free_needs_imbalance p r c tied

end Presence.Intrinsic
