import Init

/-!
# From an ordered pair to a universal gate

The only leaves are input variables. Reusing inputs and nesting finite
expressions are allowed. There are no constant symbols or spare gates.
-/
set_option autoImplicit false
namespace Presence.Gates

abbrev Gate := Bool → Bool → Bool
abbrev Input (n : Nat) := Fin n → Bool

/-- Mark one side. Return the other side exactly when both inputs match
    the marked side. This chooses how to read out a comparison. -/
def marked (m : Bool) : Gate :=
  fun a b => if a = m ∧ b = m then !m else m

def nandGate : Gate := fun a b => !(a && b)
def norGate : Gate := fun a b => !(a || b)

theorem mark_true : marked true = nandGate := by
  funext a b
  cases a <;> cases b <;> rfl

theorem mark_false : marked false = norGate := by
  funext a b
  cases a <;> cases b <;> rfl

inductive Term (n : Nat) where
  | var (i : Fin n)
  | app (left right : Term n)
  deriving Repr

variable {n : Nat}

def eval (g : Gate) (ρ : Input n) : Term n → Bool
  | .var i => ρ i
  | .app l r => g (eval g ρ l) (eval g ρ r)

/-- All functions of any positive finite number of inputs. -/
def Universal (g : Gate) : Prop :=
  ∀ (n : Nat) (f : Input (n+1) → Bool), ∃ t : Term (n+1), ∀ ρ, eval g ρ t = f ρ

theorem no_nullary_term (t : Term 0) : False := by
  induction t with
  | var i => exact Fin.elim0 i
  | app _ _ ih _ => exact ih

namespace Term

def inv (a : Term n) := app a a

def both (m : Bool) (a b : Term n) :=
  if m then (app a b).inv else app a.inv b.inv

def either (m : Bool) (a b : Term n) :=
  (both m a.inv b.inv).inv

def mux (m : Bool) (c t e : Term n) :=
  either m (both m c t) (both m c.inv e)

/-- Manufacture a constant from a leaf, even when its value is unknown. -/
def fixed (m : Bool) (seed : Term n) (v : Bool) :=
  let z := app seed seed.inv
  if v = m then z else z.inv

@[simp] theorem eval_inv (m : Bool) (ρ : Input n) (a : Term n) :
    eval (marked m) ρ a.inv = !(eval (marked m) ρ a) := by
  simp only [inv, eval]
  cases eval (marked m) ρ a <;> cases m <;> rfl

@[simp] theorem eval_both (m : Bool) (ρ : Input n) (a b : Term n) :
    eval (marked m) ρ (both m a b) = (eval (marked m) ρ a && eval (marked m) ρ b) := by
  cases m <;> simp only [both, Bool.false_eq_true, ↓reduceIte, eval_inv, eval]
  · cases eval (marked false) ρ a <;> cases eval (marked false) ρ b <;> rfl
  · cases eval (marked true) ρ a <;> cases eval (marked true) ρ b <;> rfl

@[simp] theorem eval_either (m : Bool) (ρ : Input n) (a b : Term n) :
    eval (marked m) ρ (either m a b) = (eval (marked m) ρ a || eval (marked m) ρ b) := by
  simp only [either, eval_inv, eval_both]
  cases eval (marked m) ρ a <;> cases eval (marked m) ρ b <;> rfl

@[simp] theorem eval_mux (m : Bool) (ρ : Input n) (c t e : Term n) :
    eval (marked m) ρ (mux m c t e) =
      if eval (marked m) ρ c then eval (marked m) ρ t else eval (marked m) ρ e := by
  simp only [mux, eval_inv, eval_either, eval_both]
  cases eval (marked m) ρ c <;> simp

@[simp] theorem eval_fixed (m : Bool) (ρ : Input n) (seed : Term n) (v : Bool) :
    eval (marked m) ρ (fixed m seed v) = v := by
  have h : eval (marked m) ρ (app seed seed.inv) = m := by
    simp only [eval, eval_inv]
    cases eval (marked m) ρ seed <;> cases m <;> rfl
  unfold fixed
  dsimp only
  split <;> simp only [eval_inv, h] <;> cases v <;> cases m <;> simp_all

end Term

def prepend {k : Nat} (b : Bool) (tail : Input k) : Input (k+1) :=
  Fin.cases b tail

/-- Keep the original seed as the remaining truth table shrinks to arity zero. -/
def compile (m : Bool) (seed : Term n) :
    (k : Nat) → (Input k → Bool) → (Fin k → Term n) → Term n
  | 0, f, _ => Term.fixed m seed (f (fun i => Fin.elim0 i))
  | k+1, f, xs =>
    Term.mux m (xs 0)
      (compile m seed k (fun ρ => f (prepend true ρ)) (fun i => xs i.succ))
      (compile m seed k (fun ρ => f (prepend false ρ)) (fun i => xs i.succ))

theorem compile_correct (m : Bool) (seed : Term n) (ρ : Input n)
    (k : Nat) (f : Input k → Bool) (xs : Fin k → Term n) :
    eval (marked m) ρ (compile m seed k f xs) = f (fun i => eval (marked m) ρ (xs i)) := by
  induction k with
  | zero =>
    rw [compile, Term.eval_fixed]
    apply congrArg f
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    simp only [compile, Term.eval_mux, ih]
    cases h : eval (marked m) ρ (xs 0) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      apply congrArg f <;> funext i <;> refine Fin.cases ?_ (fun _ => rfl) i <;>
      exact h.symm

theorem marked_universal (m : Bool) : Universal (marked m) := by
  intro k f
  exact ⟨compile m (.var 0) (k+1) f Term.var,
    fun ρ => compile_correct m (.var 0) ρ (k+1) f Term.var⟩

end Presence.Gates
