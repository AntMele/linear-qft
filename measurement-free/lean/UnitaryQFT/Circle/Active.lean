import UnitaryQFT.Circle.Lookup
import UnitaryQFT.Multiplicity.Truncate
import UnitaryQFT.Slot.Receipt

/-! Only the first k choices contribute to the power of pi. Reset the other addresses before accessing the shared table. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Circle

variable {g p l k m n d s r a b i j K H q w : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}

open Calibration Select


open Multiplicity

def weight (z : WithDegree m p) (i : Fin m) :=
  if i.val < z.1.val then (z.2 i).val+1 else 0
def mass (z : WithDegree m p) := ∑ i, weight z i

theorem mass_fits (h : m ≤ 2^p) (z : WithDegree m p) : mass z < 2^Slot.width p :=
  Slot.fits h _ fun i => by have := ZMod.val_lt (z.2 i); unfold weight;split <;> omega

def accepts (c : Compact.Machine) (z : WithDegree m p) :=
  Slot.allUsed (z.1,response c (truncate z.1.val z.2))

theorem accepts_iff (c : Compact.Machine) {z : WithDegree m p} (h : mass z ≤ 2*2^p) :
    accepts c z = true ↔ ∀ i, i.val < z.1.val → digit (z.2 i) = true := by
  have ht : (∑ i, (truncate z.1.val z.2 i).val) ≤ 2*2^p := by
    refine le_trans (sum_le_sum (g:=weight z) fun i _ => ?_) h
    unfold weight truncate
    split <;> simp
  simp only [accepts,Slot.allUsed,decide_eq_true_eq,response_ok c ht]
  exact forall_congr' fun i => imp_congr_right fun hi => by rw [truncate,if_pos hi]

def charge (p m : ℕ) := 9000000*(m+1)*(p+1)

def weightCode (p : ℕ) (i : Fin m) :
    Code (fun z : WithDegree m p => (↑(weight z i) : Slot.Count p)) (400000*(p+1)) := by
  let z := Wires.root (WithDegree m p)
  let t := z.fst.project (wordOrder _) (leConst _ i.val)
  refine ((Slot.chooseWord t.inv (z.snd.idx i).word (Slot.width p) 1).same ?_).weaken
    (by unfold Slot.width;omega)
  intro x
  simp [weight,z,Wires.root,Wires.fst,Wires.snd,Wires.idx]

def massCode (p m : ℕ) :
    Code (fun z : WithDegree m p => (↑(mass z) : Slot.Count p)) (charge p m) :=
  ((Slot.tally (f:=fun i (z : WithDegree m p) => (↑(weight z i):Slot.Count p)) (weightCode p)).same
    (fun z => Slot.tally_eq (weight z))).weaken (by unfold Slot.cost Slot.width charge;ring_nf;omega)

def acceptCode (h : Ready c m p) :
    Code (accepts (m:=m) (p:=p) c) (charge p m+price c*2^p) := by
  let v := (Wires.root (WithDegree m p)).fst.word
  let d := (stripAll p m).thenDo (arr (wordOrder p) m) (lookup h)
  refine ((v.both d).thenDo (joinOrder (wordOrder _) (lineOrder m)) (Slot.allCode m p)).weaken ?_
  unfold Slot.allCost Slot.oneCost Slot.width charge
  ring_nf;omega

theorem slots_larger (hp : 1 ≤ p) : slots p ≤ slots (p+5) := by
  unfold slots
  apply Nat.add_le_add_right
  apply (Nat.le_div_iff_mul_le (by omega : 0 < p+5)).2
  calc
    _ ≤ 2^p/p*(p*32) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by rw [←mul_assoc,pow_add];exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

end Circle

end UnitaryQFT.Preprocessing.Wired
