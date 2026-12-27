import Presence.Selection

/-!
# Asymmetry without a privileged occasion

We forget list order but retain multiplicity. A value exchange that can be
undone by a permutation leaves no structural distinction between the values
in this model. Counting is a tool of the analysis, not a consequence of
experience or an alleged activity of the subject.
-/
set_option autoImplicit false
namespace Presence.Intrinsic
open FromExperience Gates

-- Match the equality used by List.Perm.count_eq in Lean 4.19.
local instance : BEq (Bool × Bool) := instBEqOfDecidableEq

abbrev onlyZero : Bool × Bool := (true, false)
abbrev onlyOne : Bool × Bool := (false, true)
abbrev both : Bool × Bool := (true, true)

def Unbalanced (xs : Record) : Prop := ¬ List.Perm (exchange xs) xs

theorem count_exchange (xs : Record) (p : Bool × Bool) :
    (exchange xs).count p = xs.count p.swap := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    change List.count p (q.swap :: exchange xs) = _
    rw [List.count_cons, List.count_cons, ih]
    obtain ⟨a,b⟩ := p
    obtain ⟨c,d⟩ := q
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

/- Match rows directly. The general List.perm_iff_count in Lean 4.19
   brings in classical choice. A search of a finite list suffices here. -/
private theorem move_to_front (a : Bool × Bool) (xs : Record)
    (positive : 0 < xs.count a) : ∃ ys, xs.Perm (a :: ys) := by
  induction xs with
  | nil => exact False.elim (Nat.lt_irrefl 0 positive)
  | cons b bs ih =>
    by_cases same : b = a
    · subst b
      exact ⟨bs, .refl _⟩
    · rw [List.count_cons_of_ne same] at positive
      obtain ⟨ys, perm⟩ := ih positive
      exact ⟨b :: ys, (perm.cons b).trans (.swap _ _ _)⟩

private theorem match_rows {xs ys : Record}
    (counts : ∀ v, xs.count v = ys.count v) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons a ys =>
      have eq := counts a
      rw [List.count_cons_self] at eq
      exact False.elim (Nat.zero_ne_add_one _ eq)
  | cons a xs ih =>
    have pos : 0 < ys.count a := by
      rw [← counts a, List.count_cons_self]
      exact Nat.zero_lt_succ _
    obtain ⟨zs, perm⟩ := move_to_front a ys pos
    have tails : ∀ v, xs.count v = zs.count v := by
      intro v
      have eq := (counts v).trans (perm.count_eq v)
      rw [List.count_cons, List.count_cons] at eq
      exact Nat.add_right_cancel eq
    exact ((ih tails).cons a).trans perm.symm

theorem balanced_iff (xs : Record) :
    List.Perm (exchange xs) xs ↔ xs.count onlyZero = xs.count onlyOne := by
  constructor
  · intro h
    exact (count_exchange xs onlyOne).symm.trans (h.count_eq onlyOne)
  · intro h
    apply match_rows
    rintro ⟨a,b⟩
    rw [count_exchange]
    cases a <;> cases b <;> first | rfl | exact h | exact h.symm

theorem unbalanced_iff (xs : Record) :
    Unbalanced xs ↔ xs.count onlyZero ≠ xs.count onlyOne :=
  not_congr (balanced_iff xs)

def asTrace (xs : Record) : Trace (Fin xs.length) Bool :=
  ⟨fun i q => (if q then (xs.get i).2 else (xs.get i).1) = true⟩

/-- Each quality occurs alone, repeats, and occurs with the other. The
    ordered test succeeds but renaming just permutes the first two rows. -/
def balancedExample : Record := [onlyZero, onlyOne, both]

theorem ordered_is_weaker :
    firstSolo balancedExample = some false ∧
    firstSolo (exchange balancedExample) = some true ∧
    ¬ Unbalanced balancedExample :=
  ⟨rfl, rfl, fun h => h ((balanced_iff _).mpr rfl)⟩

theorem example_rich : (asTrace balancedExample).Profile true true true := by
  have together : (asTrace balancedExample).Together :=
    ⟨⟨2, by decide⟩, false, true, rfl, rfl, by decide⟩
  have repeat0 : (asTrace balancedExample).Repetition :=
    ⟨⟨0, by decide⟩, ⟨2, by decide⟩, false, rfl, rfl, by decide⟩
  exact ⟨⟨⟨2, by decide⟩, false, rfl⟩,
    iff_of_true ((asTrace balancedExample).together_implies_distinction together) rfl,
    iff_of_true repeat0 rfl, iff_of_true together rfl⟩

/-- An example with no time series. -/
theorem one_joint_appearance :
    (asTrace [both]).Present ∧ ¬ Unbalanced [both] :=
  ⟨⟨⟨0, by decide⟩, false, rfl⟩, fun h => h (.refl _)⟩

abbrev Reader := Record → Gate

def IgnoresOrder (read : Reader) :=
  ∀ xs ys : Record, xs.Perm ys → ∀ a b, read xs a b = read ys a b

def RenamesAt (read : Reader) (xs : Record) :=
  ∀ a b, read (exchange xs) (!a) (!b) = !(read xs a b)

/-- List order and gate argument order are separate symmetries. -/
theorem order_free_needs_imbalance {read : Reader} {xs : Record}
    (perm : IgnoresOrder read) (labels : RenamesAt read xs)
    (comm : OrderFree (read xs)) : Unbalanced xs := by
  intro fixed
  have eq : read xs false true = !(read xs false true) :=
    (perm _ _ fixed false true).symm.trans
      ((labels true false).trans (congrArg Bool.not (comm true false)))
  cases v : read xs false true <;> rw [v] at eq <;> contradiction

/-- A convention for an unequal record. A tie defaults to false.
    No neutrality is claimed on a tied record. -/
def heavier (xs : Record) : Bool :=
  decide (xs.count onlyZero < xs.count onlyOne)

theorem heavier_perm {xs ys : Record} (h : xs.Perm ys) :
    heavier xs = heavier ys := by
  unfold heavier
  rw [h.count_eq onlyZero, h.count_eq onlyOne]

theorem heavier_exchange {xs : Record} (h : Unbalanced xs) :
    heavier (exchange xs) = !(heavier xs) := by
  have ne := (unbalanced_iff xs).mp h
  unfold heavier
  rw [count_exchange, count_exchange]
  change decide (xs.count onlyOne < xs.count onlyZero) = _
  rcases Nat.lt_trichotomy (xs.count onlyZero) (xs.count onlyOne) with lt | eq | gt
  · simp [lt, Nat.not_lt_of_ge (Nat.le_of_lt lt)]
  · exact (ne eq).elim
  · simp [gt, Nat.not_lt_of_ge (Nat.le_of_lt gt)]

def byCount (xs : Record) : Gate := marked (heavier xs)

theorem byCount_ignores_order : IgnoresOrder byCount := by
  intro xs ys h a b
  unfold byCount
  rw [heavier_perm h]

theorem byCount_renames {xs : Record} (h : Unbalanced xs) :
    RenamesAt byCount xs := by
  intro a b
  unfold byCount
  rw [heavier_exchange h]
  exact marked_swap _ _ _

/-- A single implementation works on every unbalanced record. -/
theorem selection_iff (xs : Record) :
    (∃ read, IgnoresOrder read ∧ RenamesAt read xs ∧ Universal (read xs)) ↔
      Unbalanced xs := by
  constructor
  · rintro ⟨read, p, r, u⟩
    exact order_free_needs_imbalance p r (((universal_iff_two_laws _).mp u).2)
  · intro h
    exact ⟨byCount, byCount_ignores_order, byCount_renames h, marked_universal _⟩

end Presence.Intrinsic
