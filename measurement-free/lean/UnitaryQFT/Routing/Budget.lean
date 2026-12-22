import UnitaryQFT.Routing.Surcharge
import UnitaryQFT.Routing.Prefix

/-! Evaluate the complete budget check on the descriptors, the output of the replication circuit and the random bits. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Routing

open BitPlans BitPlans.Code Strips Drawing Lottery Events Compact
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


open Wires

abbrev Invoice (m n p s t : ℕ) := Rows m (s+t) × Ledger n p s t × Pad p

def invoicePins (m n p s t : ℕ) :=
  joinOrder (rowsPins m (s+t)) (joinOrder (ledgerPins n p s t) (wordOrder (3*2^p)))

def bulk (m n p k : ℕ) := (m+n+1)*(p+k+2)+2^p

def payable (b : ℕ) (z : Invoice m n p s t) :=
  passes b (form z.1) z.2.1.1 z.2.1.2 z.2.2

def counters (b : ℕ) (z : Invoice m n p s t) : Counters p :=
  (↑(spent (form z.1) z.2.1.1 z.2.1.2),↑(Events.debit b z.2.1.1 z.2.1.2),z.2.2)

set_option maxHeartbeats 650000 in
def countersCode (m n p s t b : ℕ) :
    Code (counters (m:=m) (n:=n) (p:=p) (s:=s) (t:=t) b)
      (11000000*bulk m n p (s+t)) := by
  let r := root (Invoice m n p s t)
  let a := r.fst.project (rowsPins m (s+t)) (surchargeCode m (s+t) p)
  let v := r.snd.fst.project (ledgerPins n p s t) (totalDraws n p s t)
  let u := r.snd.fst.project (ledgerPins n p s t) (totalPrice n p s t b)
  let out := (v.plus a).both (u.both r.snd.snd.word)
  refine (out.same ?_).weaken (by unfold bulk width;ring_nf;omega)
  intro x
  simp only [counters,spent,Nat.cast_add,add_assoc]
  rfl

def checkCode (hk : s+t < p) (hm : m ≤ 2^p) (hn : n ≤ 2^(2*p)) (hb : b ≤ p) :
    Code (payable (m:=m) (n:=n) (p:=p) (s:=s) (t:=t) b)
      (13000000*bulk m n p (s+t)) := by
  let a := (countersCode m n p s t b).thenDo (counterPins p) (chargeCode p)
  refine (a.same ?_).weaken (by unfold bulk width;ring_nf;omega)
  intro z
  simp only [payable,counters,chargeOk,Events.passes,ZMod.val_natCast,
    Nat.mod_eq_of_lt (spent_fits (v:=z.2.1.1) hn z.2.1.2 hk hm (form z.1)),
    Nat.mod_eq_of_lt (price_fits (v:=z.2.1.1) hn z.2.1.2 hb)]

end Routing

end UnitaryQFT.Preprocessing.Wired
