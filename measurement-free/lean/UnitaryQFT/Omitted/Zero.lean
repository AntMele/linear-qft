import UnitaryQFT.Omitted.Words

/-! The acceptance flag checks the queried digits, the three extra bits and the prefix of zeros. The tests use independent registers. -/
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

def prefixTest (b : Bool) (x y : ℕ) (u : Checks.Random p) : Bool :=
  b && Payment.coin (↑x) (↑y) u

def paid (z : WithCoins c p) : Bool :=
  prefixTest (Circle.accepts c (indices z.1)) (credit z.1.1.2.1) (amount z.1) z.2

def price (c : Compact.Machine) :=
  digitCost c + 14*(18+Checks.factor c) + 36000000 + costSum c

theorem flip (x : Word 3) : (!decide (x = 0)) = (x != 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,bne_iff_ne]

def paidCode (h : Ready c p) : Code (paid (p:=p) (c:=c)) (price c*2^p) := by
  let z := Wires.root (WithCoins c p)
  let a := z.fst.project (b:=inputWidth c p) (inputPins c p) (digitCode h)
  let b := z.fst.fst.snd.fst.project (countOrder p) (creditCode h.plan)
  let d := z.fst.project (b:=inputWidth c p) (inputPins c p) (sumCode h.plan)
  let r := z.snd.snd.word
  let e := (b.both (d.both r)).thenDo (Routing.counterPins (p+4)) (Routing.chargeCode (p+4))
  let t := (z.snd.fst.project (wordOrder _) (isZero 3)).inv
  refine ((a.meet (t.meet e)).same ?_).weaken ?_
  · intro x
    unfold paid prefixTest Payment.coin
    simp only [←flip]
    rfl
  · have hi := input_le h.plan
    have hg := count_le h.plan
    have := Nat.lt_two_pow_self (n:=p)
    unfold Routing.width price
    rw [pow_add]
    ring_nf at hi hg ⊢
    omega

end Omitted

end UnitaryQFT.Preprocessing.Wired
