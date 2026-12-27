import Init

/-!
# When does a repeatable step give counting?

The extra premise is a recursor with a uniqueness law for *all* label
types in the same universe. The first three results use no numbering of X.
-/
set_option autoImplicit false
namespace Presence.Counting

structure Chain (X : Type) where
  start : X
  step : X → X

variable {X : Type} {c : Chain X}

structure Recursor (c : Chain X) where
  fold (A : Type) (a : A) (f : A → A) : X → A
  base (A : Type) (a : A) (f : A → A) : fold A a f c.start = a
  advance (A : Type) (a : A) (f : A → A) (x : X) :
    fold A a f (c.step x) = f (fold A a f x)
  unique (A : Type) (a : A) (f : A → A) (h : X → A)
    (hz : h c.start = a) (hs : ∀ x, h (c.step x) = f (h x)) :
    ∀ x, h x = fold A a f x

namespace Recursor
variable (r : Recursor c)

include r in
theorem endomorphism (h : X → X) (hz : h c.start = c.start)
    (hs : ∀ x, h (c.step x) = c.step (h x)) (x : X) : h x = x :=
  (r.unique X c.start c.step h hz hs x).trans
    (r.unique X c.start c.step id rfl (fun _ => rfl) x).symm

def readTag (s : Chain X) : Option X → X
  | none => s.start
  | some x => s.step x

def tag : X → Option X := r.fold (Option X) none (fun t => some (readTag c t))

theorem tag_start : r.tag c.start = none := r.base _ _ _

theorem tag_next (x : X) : r.tag (c.step x) = some x := by
  have next (y : X) : r.tag (c.step y) = some (readTag c (r.tag y)) := r.advance _ _ _ y
  have back : readTag c (r.tag x) = x := by
    apply r.endomorphism (fun y => readTag c (r.tag y)) _ _ x
    · exact congrArg (readTag c) r.tag_start
    · intro y
      exact congrArg (readTag c) (next y)
  rw [next, back]

include r in
theorem step_ne_start (x : X) : c.step x ≠ c.start := by
  intro eq
  have h := congrArg r.tag eq
  rw [r.tag_next, r.tag_start] at h
  contradiction

include r in
theorem step_injective {x y : X} (h : c.step x = c.step y) : x = y := by
  have h' := congrArg r.tag h
  rw [r.tag_next, r.tag_next] at h'
  exact Option.some.inj h'

include r in
theorem induction_rule (P : X → Prop) (hz : P c.start)
    (hs : ∀ x, P x → P (c.step x)) (x : X) : P x := by
  let advanceP : Subtype P → Subtype P := fun y => ⟨c.step y.val, hs y.val y.property⟩
  let h := r.fold (Subtype P) ⟨c.start, hz⟩ advanceP
  have he : (h x).val = x := by
    apply r.endomorphism (fun y => (h y).val) _ _ x
    · exact congrArg Subtype.val (r.base _ _ _)
    · intro y
      exact congrArg Subtype.val (r.advance _ _ _ y)
  exact he ▸ (h x).property

def plus (x : X) : X → X := r.fold X x c.step
def times (x : X) : X → X := r.fold X c.start (fun y => r.plus y x)

theorem plus_zero (x : X) : r.plus x c.start = x := r.base _ _ _
theorem plus_step (x y : X) : r.plus x (c.step y) = c.step (r.plus x y) := r.advance _ _ _ _
theorem zero_plus (x : X) : r.plus c.start x = x :=
  r.induction_rule (fun y => r.plus c.start y = y) (r.plus_zero c.start)
    (fun y ih => (r.plus_step _ y).trans (congrArg c.step ih)) x

theorem one_plus_one :
    r.plus (c.step c.start) (c.step c.start) = c.step (c.step c.start) := by
  rw [r.plus_step, r.plus_zero]

def index : X → Nat := r.fold Nat 0 Nat.succ

theorem index_plus (x y : X) : r.index (r.plus x y) = r.index x + r.index y := by
  have zero : r.index c.start = 0 := r.base _ _ _
  have step (a : X) : r.index (c.step a) = Nat.succ (r.index a) := r.advance _ _ _ a
  induction y using r.induction_rule with
  | hz => rw [r.plus_zero, zero, Nat.add_zero]
  | hs y ih => rw [r.plus_step, step, ih, step, Nat.add_succ]

theorem index_times (x y : X) : r.index (r.times x y) = r.index x * r.index y := by
  have zero : r.index c.start = 0 := r.base _ _ _
  have step (a : X) : r.index (c.step a) = Nat.succ (r.index a) := r.advance _ _ _ a
  have base : r.times x c.start = c.start := r.base _ _ _
  have next (a : X) : r.times x (c.step a) = r.plus (r.times x a) x := r.advance _ _ _ a
  induction y using r.induction_rule with
  | hz => rw [base, zero, Nat.mul_zero]
  | hs y ih => rw [next, r.index_plus, ih, step, Nat.mul_succ]

end Recursor

def alternating : Chain Bool := ⟨false, Bool.not⟩

theorem repeat_without_counting : (∀ x, alternating.step x ≠ x) ∧
    ¬Nonempty (Recursor alternating) := by
  refine ⟨by unfold alternating; decide, ?_⟩
  rintro ⟨r⟩
  exact r.step_ne_start true rfl

/-- A concrete inhabitant, to rule out a vacuous conditional theory. -/
def standard : Chain Nat := ⟨0, Nat.succ⟩

def counting : Recursor standard where
  fold A a f := Nat.rec (motive := fun _ => A) a (fun _ y => f y)
  base _ _ _ := rfl
  advance _ _ _ _ := rfl
  unique _ a f h hz hs n := by
    induction n with
    | zero => exact hz
    | succ n ih => exact (hs n).trans (congrArg f ih)
end Presence.Counting
