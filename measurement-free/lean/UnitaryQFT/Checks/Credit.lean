import UnitaryQFT.Checks.Charge

/-! A choice of labels, rotation digits and reciprocal factors already supplies powers of two. This credit subtracts them from the common test. The additional three bits supply the nonconstant branch probability. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Checks

open BitPlans BitPlans.Code Order Routing Drawing Multiplicity Sampling
open Distant renaming Counts → Dims
open BitPairs (Streams)
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff


def refund (x : Dims p) := tax x + (4*p+15)*degree x
def credit (x : Dims p) := refund x + 3
def widthAt (p : ℕ) := Routing.width (p+4)
abbrev Meter (p : ℕ) := Word (widthAt p)

theorem breakdown (x : Dims p) :
    credit x = 2*p*Gaps.pop (active x) + (5*p+15)*degree x + (p+3) := by
  unfold credit refund tax Multiplicity.fee
  ring

theorem credit_small (hp : 2 ≤ p) {x : Dims p} (hx : 0 < degree x) :
    4*credit x ≤ 128*p*degree x := by
  have hh := tax_le hx
  have hs := Nat.mul_le_mul_right (degree x) hp
  unfold credit refund
  nlinarith

theorem square (hp : 4 ≤ p) : p^2 ≤ 2^p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [pow_succ 2]
    nlinarith

def countActive (g p : ℕ) :
    Code (active (g:=g) (p:=p)) (400000*g*(p+1)) := by
  let z := Wires.root (ListOf g p)
  let a := fun i : Fin g => ((z.idx i).project (wordOrder p) (isZero p)).inv
  refine ((Code.gather (Index.fin g) boolOrder a).same ?_).weaken
    (by simp only [Index.fin];ring_nf;omega)
  intro x
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [active,z,Wires.root,Wires.idx]

def scaledCount (g p w : ℕ) :
    Code (fun z : ListOf g p => (↑(2*p*Gaps.pop (active z)) : Word w))
      (g + 400000*g*(p+1) + (g*(133*w+1)+7*w)) := by
  refine ((countActive g p).thenDo (lineOrder g) (weighted (Index.fin g) w (2*p))).same ?_
  intro x
  simp [Gaps.pop,wt]

def times (w k : ℕ) :
    Code (fun x : Word w => (k : Word w)*x) (k*(133*w+1)+7*w) := by
  let f : Read (Word w) (Word w) := fun j => .inr j
  refine (sumRead (Index.fin k) (v:=fun _ x => x) (r:=fun _ => f)
    (fun _ _ _ => rfl)).same ?_
  intro x
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

def timesCost (g p w : ℕ) := Slot.width p + (Slot.width p + sumCost g p + 6*w) +
  ((5*p+15)*(133*w+1)+7*w)+w

def scaledDegree (hg : g ≤ 2^p) (w : ℕ) :
    Code (fun x : ListOf g p => (↑((5*p+15)*degree x) : Word w)) (timesCost g p w) := by
  let a := (sumCode g p).thenDo (wordOrder _) (liftWidth _ w)
  refine ((a.thenDo (wordOrder _) (times w (5*p+15))).same ?_).weaken (by unfold timesCost;omega)
  intro x
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (sum_lt hg x),Nat.cast_mul]

end Checks

end UnitaryQFT.Preprocessing.Wired
