import UnitaryQFT.Omitted.Zero

/-! We average the test over the bits used only in the first pass. The distance word never wraps on the contributing inputs. -/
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

noncomputable def paidAverage (z : Readout c p) : ℂ :=
  avg (fun u : Checks.Random p => if paid (z,u) then 1 else 0)

def paymentCost (c : Compact.Machine) := 9*price c + 2000

def testCoins (h : Ready c p) : Block (paidAverage (c:=c) (p:=p)) (paymentCost c*2^p) := by
  refine ((Block.test (paidCode h)).average (Checks.randomOrder p)).bound ?_
  have := Nat.lt_two_pow_self (n:=p)
  unfold paymentCost Checks.bits
  rw [pow_add]
  ring_nf
  omega

theorem prefix_avg (b : Bool) (x y : ℕ) :
    avg (fun u : Checks.Random p => if prefixTest b x y u then (1:ℂ) else 0) = cash p x y b := rfl

theorem paid_as_cash (t : Readout c p) : paidAverage t =
    cash p (credit t.1.2.1) (amount t) (Circle.accepts c (indices t)) :=
  prefix_avg (Circle.accepts c (indices t)) (credit t.1.2.1) (amount t)

theorem prob_as_cash (v : Data c p) (a : Angles p) : probability v a =
    cash p (credit v.2.1) (Payment.total v a) (Circle.accepts c (digitRequest v.2.1 a)) := rfl

theorem paid_eq (h : Aligned.Ready c p) {x : Dims p} (hx : degree x ≤ Select.slots p)
    (hf : Distant.fits x = true) (X : Streams) (z : Labels c p) (a : Angles p) :
    paidAverage (data X x z,a) = probability (data X x z) a := by
  have he : amount (data X x z,a) = total (data X x z) a := by
    unfold amount Payment.total
    dsimp only
    rw [distance_eq h hx hf]
    rfl
  rw [paid_as_cash,prob_as_cash,he]
  rfl

end Omitted

end UnitaryQFT.Preprocessing.Wired
