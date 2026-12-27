import Presence.Gates

/-!
# From a NAND cell to addition

Words are little-endian lists. Each bit cell uses only NAND. List
recursion, wiring, the initial carry and evaluation in Nat are external
resources. In particular, this proof uses induction.
-/
set_option autoImplicit false
namespace Presence.Arithmetic
open Gates (nandGate)

def neg (a : Bool) : Bool := nandGate a a
def meet (a b : Bool) : Bool := neg (nandGate a b)
def join (a b : Bool) : Bool := nandGate (neg a) (neg b)
def diff (a b : Bool) : Bool := meet (join a b) (nandGate a b)

def low (a b c : Bool) := diff (diff a b) c
def high (a b c : Bool) := join (meet a b) (meet (diff a b) c)

def bit (b : Bool) : Nat := if b then 1 else 0

theorem cell : ∀ a b c, bit (low a b c) + 2 * bit (high a b c) =
    bit a + bit b + bit c := by decide

def value : List Bool → Nat
  | [] => 0
  | a :: as => bit a + 2 * value as

def finalCarry (c : Bool) := if c then [true] else []

/-- Pad a shorter operand with zeros and retain the final carry. -/
def add : List Bool → List Bool → Bool → List Bool
  | [], [], c => finalCarry c
  | [], b :: bs, c => low false b c :: add [] bs (high false b c)
  | a :: as, [], c => low a false c :: add as [] (high a false c)
  | a :: as, b :: bs, c => low a b c :: add as bs (high a b c)
termination_by xs ys _ => xs.length + ys.length

theorem add_value (xs ys : List Bool) (c : Bool) :
    value (add xs ys c) = value xs + value ys + bit c := by
  induction xs, ys, c using add.induct with
  | case1 c => rw [add]; cases c <;> rfl
  | case2 b bs c ih =>
    have h := cell false b c
    simp only [add, value, ih]
    have hf : bit false = 0 := rfl
    omega
  | case3 a as c ih =>
    have h := cell a false c
    simp only [add, value, ih]
    have hf : bit false = 0 := rfl
    omega
  | case4 a as b bs c ih =>
    have h := cell a b c
    simp only [add, value, ih]
    omega

theorem sum_correct (xs ys : List Bool) :
    value (add xs ys false) = value xs + value ys :=
  add_value xs ys false

end Presence.Arithmetic
