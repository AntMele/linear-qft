import UnitaryQFT.Routing.Register

/-! Only accepted inputs need the exact table answers. On every rejected input the budget check makes the amplitude zero. -/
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
variable {c : Machine}

def readSize (c : Machine) (w : ℕ) := (10*readCharge c+6)*2^w

noncomputable def computed (hw : Window c n p w) (h b : ℕ) (x : Ledger n p s t) :=
  slotProduct hw h b (attach c w h x)

set_option maxHeartbeats 600000 in
def registerRead (hw : Window c n p w) (q : Ready p (s+t) h b d) :
    Block (computed (s:=s) (t:=t) hw h b)
      (registerCost*(n*p) + 600*(n*(p+(s+t)+2)) + readSize c w) := by
  let a := (root (Ledger n p s t)).read (ledgerPins n p s t)
  let u := a.both (lookupCode h s t hw)
  refine ((registerBlock hw q).pull (answeredPins n p w s t) u).bound ?_
  have hi : Select.slots w ≤ 2*2^w :=
    (Nat.le_mul_of_pos_right _ (show 0 < w by have := hw.more;omega)).trans (Select.slots_space w)
  unfold readSize
  ring_nf
  omega

noncomputable def contribution (h b : ℕ) (z : Invoice m n p s t) :=
  if payable b z then Events.product h b z.2.1.1 z.2.1.2 else 0

def contributionSize (c : Machine) (m n p k w : ℕ) :=
  registerCost*(n*p) + 120000000*bulk m n p k + readSize c w

def contributionBlock (hw : Window c n p w) (q : Ready p (s+t) h b d)
    (hk : s+t < p) (hm : m ≤ 2^p) (hn : n ≤ 2^(2*p)) :
    Block (contribution (m:=m) (n:=n) (s:=s) (t:=t) (p:=p) h b)
      (contributionSize c m n p (s+t) w) := by
  let r := root (Invoice m n p s t)
  let u := r.snd.fst.act (ledgerPins n p s t) (registerRead hw q)
  let ck := checkCode hk hm hn q.width
  refine ((Routing.filter u ck).same ?_).bound ?_
  · intro x
    unfold contribution
    split
    · rename_i hpass
      have hcut : Events.debit b x.2.1.1 x.2.1.2 ≤ 3*2^p := by
        simp only [payable,Events.passes,Bool.and_eq_true,decide_eq_true_eq] at hpass
        exact hpass.1.2
      exact register_eq hw x.2.1 hcut
    · rfl
  · unfold contributionSize bulk
    ring_nf
    omega

end Routing

end UnitaryQFT.Preprocessing.Wired
