import Presence.Dynamics

/-!
# What does a visible return establish?

Assume one stable observation map from states to qualities. Testing that
assumption is separate from testing determinism of the state transitions.
-/
set_option autoImplicit false
namespace Presence.Observation
open History Dynamics

variable {X Q : Type}

/-- A difference survives inference back through *any* fixed observation
    map. If the state stayed the same, the reading would be the same. -/
theorem visible_change {s : Nat → X} (see : X → Q)
    (changed : Changes (see ∘ s)) : Changes s := by
  obtain ⟨n, moved⟩ := changed
  exact ⟨n, fun eq => moved (congrArg see eq)⟩

/-- Does every visible A-B-A pattern recover the original state at
    the same endpoints? The three positions need not be consecutive. -/
def ReflectsReturn (see : X → Q) : Prop :=
  ∀ a b c, see a ≠ see b → see c = see a → c = a

/-- As long as some visible contrast exists, reflecting *all* such
    patterns is equivalent to distinguishing every pair of states.
    The unrestricted quantifier matters. A particular process may only
    visit a subset of the triples. -/
theorem reflects_return_iff (see : X → Q) [DecidableEq Q]
    (contrast : ∃ x y, see x ≠ see y) :
    ReflectsReturn see ↔ ∀ a c, see c = see a → c = a := by
  constructor
  · rintro reflects a c eq
    obtain ⟨x, y, diff⟩ := contrast
    by_cases h : see a = see x
    · exact reflects a y c (fun e => diff (h.symm.trans e)) eq
    · exact reflects a x c h eq
  · exact fun injective a _ c _ eq => injective a c eq

/-- Consecutive states of a fixed deterministic process. -/
def Runs (s : Nat → X) (step : X → X) : Prop := ∀ n, s (n + 1) = step (s n)

/-- The observation retains enough information for the next *visible*
    value to be determined. The underlying step alone does not ensure it. -/
def DeterminesNext (see : X → Q) (step : X → X) : Prop :=
  ∀ x y, see x = see y → see (step x) = see (step y)

theorem visible_successor {s : Nat → X} {step : X → X} {see : X → Q}
    (run : Runs s step) (enough : DeterminesNext see step) :
    SameSuccessor (see ∘ s) := by
  intro i j eq
  exact (congrArg see (run i)).trans
    ((enough _ _ eq).trans (congrArg see (run j)).symm)

/-- Three states, two visible qualities. The first and last look alike. -/
inductive Phase where
  | start
  | middle
  | finish

open Phase

def advance : Phase → Phase
  | start => middle
  | middle => finish
  | finish => finish

def light : Phase → Bool
  | start => false
  | middle => true
  | finish => false

def path : Nat → Phase
  | 0 => start
  | 1 => middle
  | _ + 2 => finish

/-- The visible sequence is A, B, A, A, ... . Its first two transitions
    show a return. Its third violates the prediction from the first A.
    Even a fixed deterministic underlying step permits this. -/
theorem visible_return_without_visible_rule :
    Runs path advance ∧ Returns (light ∘ path) ∧ path 2 ≠ path 0 ∧
    ¬ DeterminesNext light advance ∧ ¬ SameSuccessor (light ∘ path) ∧
    ¬ ∃ g, Driven (light ∘ path) g := by
  have fails : ¬ SameSuccessor (light ∘ path) :=
    fun h => Bool.false_ne_true (h 2 0 rfl)
  refine ⟨?_, ⟨0, 2, by decide, Bool.false_ne_true, rfl⟩, ?_,
    fun h => Bool.false_ne_true (h finish start rfl), fails, ?_⟩
  · intro n
    cases n with
    | zero => rfl
    | succ k => cases k <;> rfl
  · intro eq
    cases eq
  · rintro ⟨g, h⟩
    exact fails (driven_same_successor h)

/-- Conversely, an entire visible alternation can persist under a
    deterministic step that never restores the starting state. -/
def lamp : Nat → Bool
  | 0 => false
  | n + 1 => !(lamp n)

theorem alternation_without_state_return :
    Runs (id : Nat → Nat) Nat.succ ∧ DeterminesNext lamp Nat.succ ∧
    Alternates (lamp ∘ id) ∧ ¬ Returns (id : Nat → Nat) := by
  refine ⟨fun _ => rfl, ?_, fun _ => rfl, ?_⟩
  · intro i j eq
    exact congrArg Bool.not eq
  · rintro ⟨i, j, later, _, eq⟩
    exact (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self i) later)) eq.symm

end Presence.Observation
