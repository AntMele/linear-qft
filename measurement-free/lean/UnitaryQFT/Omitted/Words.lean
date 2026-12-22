import UnitaryQFT.Omitted.Registers

/-! The distance circuit returns a word of fixed width. Its value agrees with the unbounded sum on every choice that can contribute to the average. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Omitted

open Payment Checks BitPlans BitPlans.Code Order Routing Drawing Multiplicity Sampling
open Distant renaming Counts → Dims
open BitPairs (Streams)
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff


attribute [local irreducible] Routing.width

def indices (t : Readout c p) : DigitRequest p :=
  digitRequest t.1.2.1 t.2

def distance (z : Data c p) := ((↑(charges z) : Word (Probes.counter p))).val
def amount (t : Readout c p) := distance t.1 + Circle.mass (indices t)
def costSum (c : Compact.Machine) :=
  1100000 + Circle.ratio c + 7*Checks.factor c + Checks.amountCost c

theorem distance_eq (h : Aligned.Ready c p) {x : Dims p} (hx : degree x ≤ Select.slots p)
    (hf : Distant.fits x = true) (X : Streams) (z : Labels c p) :
    distance (data X x z) = charges (data X x z) :=
  ZMod.val_natCast_of_lt (charges_lt h hx hf X z)

def indexCode (h : Aligned.Ready c p) :
    Code (indices (p:=p) (c:=c)) (400000*2^p) := by
  let z := Wires.root (Readout c p)
  let a := z.fst.snd.fst.project (countOrder p) (kCode h)
  let b := z.snd.read (anglePins p)
  refine (a.both b).weaken ?_
  have := count_le h
  have := angle_le h
  omega

def digitCost (c : Compact.Machine) := 500000 + Circle.ratio c

theorem request_le (h : Aligned.Ready c p) :
    Slot.width (p+5) + Select.slots p*(p+5) ≤ 50*2^p := by
  have := angle_le h
  have := Nat.lt_two_pow_self (n:=p)
  unfold Slot.width
  omega

def digitCode (h : Ready c p) :
    Code (fun t : Readout c p => Circle.accepts c (indices t)) (digitCost c*2^p) := by
  refine ((indexCode h.plan).thenDo (requestPins p) (Circle.acceptCode h.digits)).weaken ?_
  have := request_le h.plan
  have := Circle.small_charge c h.plan.blocks.positive (le_refl (Select.slots p))
  unfold digitCost
  rw [add_mul]
  omega

def weightCode (h : Aligned.Ready c p) :
    Code (fun t : Readout c p => (↑(Circle.mass (indices t)) : Meter p)) (digitCost c*2^p) := by
  let r := (indexCode h).thenDo (requestPins p) (Circle.massCode (p+5) (Select.slots p))
  refine ((r.thenDo (wordOrder _) (liftWidth _ (widthAt p))).same ?_).weaken ?_
  · intro t
    rw [ZMod.val_natCast_of_lt (digits_lt h (indices t))]
  · have := request_le h
    have := Circle.small_charge c h.blocks.positive (le_refl (Select.slots p))
    have := Nat.lt_two_pow_self (n:=p)
    unfold digitCost widthAt Routing.width
    rw [add_mul]
    omega

theorem sum_cost (h : Aligned.Ready c p) :
    Probes.counter p + (7*dataWidth c p + Checks.amountCost c*2^p) +
    6*widthAt p + digitCost c*2^p + 277*widthAt p + 2 ≤ costSum c*2^p := by
  have hn := data_le h
  have := Nat.lt_two_pow_self (n:=p)
  unfold costSum digitCost widthAt Routing.width Probes.counter Slot.width
  ring_nf at hn ⊢
  omega


def liftDistance [Reg A] [Fintype A] [DecidableEq A] {f : A → ℕ}
    (b : Code (fun t => (↑(f t):Word w)) n) (s : ℕ) :
    Code (fun t => (↑(↑(f t):Word w).val : Word s)) (w + n + 6*s) :=
  b.thenDo (wordOrder w) (liftWidth w s)

def amountCode (h : Aligned.Ready c p) :
    Code (fun t : Readout c p => (↑(distance t.1) : Meter p))
      (Probes.counter p + (7*dataWidth c p + Checks.amountCost c*2^p) + 6*widthAt p) := by
  let z := Wires.root (Readout c p)
  let a := z.fst.project (b:=dataWidth c p) (dataOrder c p) (Checks.chargeCode h)
  refine (liftDistance (f:=fun t => charges (z.fst.get t)) a (widthAt p)).same ?_
  intro t
  unfold distance
  rfl

theorem amount_cast (t : Readout c p) :
    (↑(distance t.1) : Meter p) + (↑(Circle.mass (indices t)) : Meter p) = ↑(amount t) :=
  (Nat.cast_add _ _).symm

def sumCode (h : Aligned.Ready c p) :
    Code (fun t : Readout c p => (↑(amount t) : Meter p)) (costSum c*2^p) :=
  (((amountCode h).plus (weightCode h)).same amount_cast).weaken (sum_cost h)

end Omitted

end UnitaryQFT.Preprocessing.Wired
