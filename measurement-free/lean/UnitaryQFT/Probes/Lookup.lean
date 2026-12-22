import UnitaryQFT.Probes.Query

/-! Read the three candidate bits at every slot in parallel, then use its tag to select one of them. The lookup charge is linear in the window and in the total length of the addresses. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Probes

open BitPairs BitPlans BitPlans.Code Order Routing
variable {p q b a w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}

variable [Reg A] [Fintype A] [DecidableEq A]

abbrev Reports (m : ℕ) := (Fin m → Kind) × Bits m × Bits m × Bits m

def reportPins (m : ℕ) := joinOrder (arr (joinOrder boolOrder boolOrder) m)
  (joinOrder (lineOrder m) (joinOrder (lineOrder m) (lineOrder m)))

def resolve (z : Reports m) : Bits m :=
  fun i => choose (z.1 i) (z.2.1 i) (z.2.2.1 i) (z.2.2.2 i)

def resolveCode (m : ℕ) : Code (resolve (m:=m)) (50000*m) := by
  let z := Wires.root (Reports m)
  let f := fun i : Fin m => chooseCode (z.fst.idx i) (z.snd.fst.idx i)
    (z.snd.snd.fst.idx i) (z.snd.snd.snd.idx i)
  exact (Code.gather (Index.fin _) boolOrder f).weaken (by simp only [Index.fin];omega)

def costAll (c : Compact.Machine) (b w m p : ℕ) :=
  3*cost c b w m p + 51000*m

def lookupCode (pre : Bool) (v : Wires A (Aligned.Views w)) (z : Wires A (Tags m p))
    (h : Select.allowance c*(m+1)*(b+2)^5 ≤ 2^b) :
    Code (fun x => lookup pre b (v.get x) (z.get x)) (costAll c b w m p) := by
  let a := queryCode pre v.fst z h
  let u := queryCode pre v.snd.fst z h
  let e := queryCode pre v.snd.snd z h
  let tags := (Wires.array (fun i => (z.idx i).snd.snd)).read (arr (joinOrder boolOrder boolOrder) m)
  let y := tags.both (a.both (u.both e))
  refine ((y.thenDo (reportPins m) (resolveCode m)).same ?_).weaken (by unfold costAll;omega)
  intro x
  exact funext (chosen pre b (v.get x) (z.get x))

def probe (pre : Bool) (X : Streams) (x : Label p) :=
  BitPairs.select X x.2.2 (address pre x).val

theorem hit (pre : Bool) {short : Bool} (hs : s ≤ 2^b) (ht : t ≤ 2^b)
    (v : Aligned.Views w) (z : Tags m p) (i : Fin m)
    (hv : valid q F short s t (z i) = true) :
    lookup pre b v z i = probe pre (streams v) (z i) := by
  have hh : (address pre (z i)).val < 2^b := by
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    cases pre
    · exact lt_of_lt_of_le hv.1.1.2 hs
    · exact lt_of_lt_of_le hv.1.2 ht
  rw [lookup,probe,index,ZMod.val_natCast,Nat.mod_eq_of_lt hh]

end Probes

end UnitaryQFT.Preprocessing.Wired
