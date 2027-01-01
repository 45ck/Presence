import Presence.Inquiry
import Presence.History

/-!
# A question chosen after recording

An observation can stand for the whole retained record. A later question
is settled if its answer is constant among cases with the same record.
We count retained bits, assuming deterministic observations, no further
access to the past and no restriction on which bits can be computed.
-/
set_option autoImplicit false
namespace Presence.Revision
open Inquiry History

variable {W O E : Type}

def Resolves (see : W → O) (q : Question W) : Prop :=
  ∀ o, Settled q (fun w => see w = o)

theorem resolves_iff (see : W → O) (q : Question W) :
    Resolves see q ↔ ∀ x y, see x = see y → q x = q y :=
  ⟨fun h x y eq => h (see y) x y eq rfl,
   fun h _ x y hx hy => h x y (hx.trans hy.symm)⟩

theorem resolves_bit_iff (p q : Question W) :
    Resolves p q ↔ Entails p q :=
  (resolves_iff p q).trans (entails_iff p q).symm

def keep (see : W → O) (extra : W → E) (w : W) := (see w, extra w)

/-- An extra observation must separate all the conflicts left open
    by the original observation. It may separate other cases too. -/
theorem repair_iff (see : W → O) (extra : W → E) (q : Question W) :
    Resolves (keep see extra) q ↔
    ∀ x y, see x = see y → q x ≠ q y → extra x ≠ extra y := by
  rw [resolves_iff]
  constructor
  · intro h x y same different eq
    exact different (h x y (Prod.ext same eq))
  · intro h x y eq
    apply Decidable.byContradiction
    exact fun ne => h x y (congrArg Prod.fst eq) ne (congrArg Prod.snd eq)

private theorem other_bit : ∀ a b c : Bool, a ≠ b → c ≠ b → c = a := by decide

/-- In a group with a common appearance and both answers possible, any
    successful extra bit partitions the group exactly as the question
    does. The polarity can differ between groups. -/
theorem bit_partition {see : W → O} {bit q : Question W}
    (works : Resolves (keep see bit) q) {x y : W}
    (same : see x = see y) (diff : q x ≠ q y) :
    ∀ z, see z = see x → (bit z = bit x ↔ q z = q x) := by
  intro z matchX
  have separates := (repair_iff see bit q).mp works
  constructor
  · exact fun eq => (resolves_iff _ _).mp works z x (Prod.ext matchX eq)
  · intro eq
    exact other_bit _ _ _ (separates x y same diff)
      (separates z y (matchX.trans same) (fun e => diff (eq.symm.trans e)))

/-- A report delivered by the cutoff is observed together with its
    contents. A missed report yields a single visible absence. -/
def report (send : W → Bool) (payload : W → E) (w : W) : Option E :=
  if send w then some (payload w) else none

/-- With a known deterministic delivery rule, even a blank report
    carries the information of its delivery bit. -/
theorem blank_iff (see : W → O) (send q : Question W) :
    Resolves (keep see (report send (fun _ => ()))) q ↔
      Resolves (keep see send) q := by
  rw [repair_iff, repair_iff]
  have same : ∀ x y, report send (fun _ => ()) x ≠ report send (fun _ => ()) y ↔
      send x ≠ send y := by
    intro x y
    exact (show ∀ a b : Bool,
      ((if a then some () else none) ≠ (if b then some () else none)) ↔ a ≠ b
      by decide) (send x) (send y)
  constructor
  · exact fun h x y e d => (same x y).mp (h x y e d)
  · exact fun h x y e d => (same x y).mpr (h x y e d)

/-- If the report may be absent in *every* case, a guarantee for all
    delivery outcomes is equivalent to settling the question without
    the report. We allow every pair of case and delivery outcome. -/
theorem arbitrary_loss_iff (see : W → O) (payload : W → E) (q : Question W) :
    Resolves (keep (fun p : W × Bool => see p.1)
      (report Prod.snd (fun p => payload p.1))) (fun p => q p.1) ↔ Resolves see q := by
  rw [resolves_iff, resolves_iff]
  constructor
  · intro h x y eq
    exact h (x, false) (y, false) (Prod.ext eq rfl)
  · intro h x y eq
    exact h x.1 y.1 (congrArg Prod.fst eq)

abbrev Stream := Nat → Bool
def now (s : Stream) := s 2
def first (s : Stream) := s 0
def middle (s : Stream) := s 1

/-- Either question alone can be answered with a bit selected in advance. -/
theorem known_question (see : W → O) (q : Question W) :
    Resolves (keep see q) q :=
  (resolves_iff _ _).mpr fun _ _ eq => congrArg Prod.snd eq

/-- The streams 000, 100 and 010 agree from the present onwards.
    A bit sufficient for the initial reading must group 000 with 010,
    making the middle reading impossible to recover. -/
theorem one_bit_fails (bit : Question Stream) :
    ¬ (Resolves (keep now bit) first ∧ Resolves (keep now bit) middle) := by
  rintro ⟨h₀, h₁⟩
  have together := (bit_partition h₀ (x := stay false) (y := depart true false)
    rfl Bool.false_ne_true (visit false true) rfl).mpr rfl
  exact (repair_iff _ _ _).mp h₁ (visit false true) (stay false)
    rfl (Ne.symm Bool.false_ne_true) together

/-- With the present still visible, retaining enough to answer either
    retrospective question is equivalent to answering every Boolean
    question about the first three readings. -/
theorem two_questions_iff (record : Stream → E) :
    (Resolves (keep now record) first ∧ Resolves (keep now record) middle) ↔
    ∀ f : Bool → Bool → Bool → Bool,
      Resolves (keep now record) (fun s => f (first s) (middle s) (now s)) := by
  constructor
  · rintro ⟨h₀,h₁⟩ f
    apply (resolves_iff _ _).mpr
    intro x y eq
    have a := (resolves_iff _ _).mp h₀ x y eq
    have b := (resolves_iff _ _).mp h₁ x y eq
    have c : now x = now y := congrArg Prod.fst eq
    change f (first x) (middle x) (now x) = f (first y) (middle y) (now y)
    rw [a, b, c]
  · exact fun h => ⟨h (fun a _ _ => a), h (fun _ b _ => b)⟩

theorem two_bits_suffice :
    Resolves (keep now (keep first middle)) first ∧
    Resolves (keep now (keep first middle)) middle :=
  ⟨(resolves_iff _ _).mpr fun _ _ eq => congrArg Prod.fst (congrArg Prod.snd eq),
   (resolves_iff _ _).mpr fun _ _ eq => congrArg Prod.snd (congrArg Prod.snd eq)⟩

end Presence.Revision
