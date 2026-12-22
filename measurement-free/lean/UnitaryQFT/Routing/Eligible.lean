import UnitaryQFT.Routing.Bounds
import UnitaryQFT.Slot.Sum

/-! Check that at least one row is selected and that all its requests fit together in the available slots. -/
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
variable [Reg A] [Fintype A] [DecidableEq A]

@[inline] def sumCode {f : Fin m → A → ℕ}
    (c : ∀ i, Code (fun z => (f i z : Word w)) g) :
    Code (fun z => (↑(∑ i, f i z) : Word w)) (Slot.cost m g w) :=
  (Slot.tally (f:=fun i z => (f i z : Word w)) c).same fun z => Slot.tally_eq (fun i => f i z)

def degreeSum (k w : ℕ) :
    Code (fun z : Descriptor k => (↑(∑ j, size (tickets (decode z) j)) : Word w))
      (Slot.cost 3 (41000*(w+k+2)) w) :=
  sumCode (f:=fun j z => size (tickets (decode z) j)) (degreeCode k w)

set_option maxHeartbeats 600000 in
def demand (m k p : ℕ) :
    Code (fun z : Rows m k => (need (form z) : Word (width p)))
      (60000000*((m+1)*(p+k+2))) := by
  let r := root (Rows m k)
  exact (sumCode (f:=fun i (z : Rows m k) => ∑ j, size (tickets (decode (z i)) j))
    (fun i => (r.idx i).project (header k) (degreeSum k (width p)))).weaken
    (by unfold Slot.cost width;ring_nf;omega)

theorem pop_zero (v : Marks m) : Gaps.pop v = 0 ↔ ∀ i, v i = false := by
  simp [Gaps.pop]

def nonemptyCode (m k : ℕ) :
    Code (fun z : Rows m k => decide (0 < Gaps.pop (chosen (form z))))
      (36000*((m+1)*(k+2))) := by
  let r := root (Rows m k)
  let c := noneSet (Index.fin m) (v:=fun i (z : Rows m k) => (decode (z i)).isSome)
    (fun i => (r.idx i).project (header k) (selectedCode k))
  refine (c.inv.same ?_).weaken (by simp only [Index.fin];ring_nf;omega)
  intro z
  apply Bool.eq_iff_iff.mpr
  simp [Nat.pos_iff_ne_zero,pop_zero,Lottery.chosen,form]

def eligibleCode (d : ℕ) (hk : k < p) (hm : m ≤ 2^p) :
    Code (fun z : Rows m k => eligible p d (form z))
      (61000000*((m+1)*(p+k+2))) := by
  let c := (demand m k p).thenDo (wordOrder (width p))
    (leConst (width p) (d*Select.slots p))
  refine (((nonemptyCode m k).meet c).same ?_).weaken (by unfold width;ring_nf;omega)
  intro z
  simp only [eligible,ZMod.val_natCast,Nat.mod_eq_of_lt (need_fits hk hm (form z))]

end Routing

end UnitaryQFT.Preprocessing.Wired
