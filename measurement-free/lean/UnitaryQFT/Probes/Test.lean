import UnitaryQFT.Probes.Batch

/-! This is the entire test for one window. We compute the answers in parallel, apply the accepted phase, and undo the lookup circuit. Its cost includes all three data streams. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Probes

open BitPairs BitPlans BitPlans.Code Order Routing Drawing
variable {p q b a w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}

variable [Reg A] [Fintype A] [DecidableEq A]

namespace Window
variable (W : Window p)

def factorCost (c : Compact.Machine) := 90000000 + 32*Select.factor c

theorem batch_le (hc : 2 ≤ p) (hb : b ≤ p) (h : m*p ≤ k*2^b) (hw : w ≤ 2^b) :
    9 * (6 * (m + m * (p + (p + (1+1)))) + costAll c b w m p) +
    m * (11000000*(p+1)) + (m+m*(p+(p+(1+1)))+m) ≤
    (factorCost c)*(k+1)*2^b := by
  have hh : m ≤ m*p := Nat.le_mul_of_pos_right _ (by omega)
  have he := Nat.mul_le_mul_left m hb
  simp only [costAll,cost,factorCost]
  ring_nf at h he hh ⊢
  omega

def testBlock (h : Aligned.Ready c p) (pre : Bool) (x : Wires A (Aligned.Views w))
    (z : Wires A (Control m p)) (hb : b ≤ p)
    (hs : W.s ≤ 2^b) (ht : W.t ≤ 2^b) (hw : w ≤ 2^b) (hm : m*p ≤ k*2^b)
    (ha : Select.allowance c*(m+1)*(b+2)^5 ≤ 2^b) :
    Block (fun y => W.test pre (streams (x.get y)) (z.get y)) (factorCost c*(k+1)*2^b) := by
  let a := (z.read (ctrlPins m p)).both (lookupCode pre x z.snd ha)
  exact (((W.responseBlock h m pre).pull (replyPins m p) a).same
    (fun y => W.response_eq pre hs ht (x.get y) (z.get y))).bound
      (batch_le h.blocks.positive hb hm hw)

def localPart (p : ℕ) : Window p := ⟨true,size p,2*size p⟩
def globalPart (p : ℕ) : Window p := ⟨false,2^p,2^p⟩

theorem local_size (p : ℕ) : 2 * size p = 2^(Select.smallWidth p+1) := by
  rw [size,pow_succ']

theorem global_ledger (h : Aligned.Ready c p) : Aligned.globalSlots p*p ≤ 64*2^p := by
  apply le_trans _ (Aligned.global_budget (p:=p) (by have := h.large;omega))
  exact Nat.mul_le_mul_left _ (le_trans (by omega : p ≤ p+2) (Nat.le_self_pow (by decide) _))

theorem twice_le {n g v : ℕ} (h : 2*n = v) : g*(1+1)*v ≤ g*4*n := by
  rw [←h]
  exact le_of_eq (by ring)

def bounded (h : Aligned.Ready c p) (pre : Bool) (x : Wires A (Aligned.Views (2*n)))
    (z : Wires A (Control m p)) (hb : b ≤ p) (hw : 2*n = 2^b)
    (ht : m*p ≤ n) (hq : Select.allowance c*(m+1)*(b+2)^5 ≤ 2^b) :
    Block (fun y => (Window.mk (p:=p) true n (2*n)).test pre (streams (x.get y)) (z.get y))
      (factorCost c*4*n) := by
  have hs : n ≤ 2^b := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hw.le
  let L : Window p := ⟨true,n,2*n⟩
  have hm : m*p ≤ 1*2^b := by rw [one_mul]; exact ht.trans hs
  exact (L.testBlock h pre x z hb hs hw.le hw.le hm hq).bound (twice_le hw)

section
attribute [local irreducible] Aligned.depthOf BitPairs.size Select.smallWidth Select.cutoff

def nearBlock (h : Aligned.Ready c p) (pre : Bool) (x : Wires A (Aligned.Views (2*size p)))
    (z : Wires A (Control (2^Aligned.depthOf p) p)) :
    Block (fun y => (localPart p).test pre (streams (x.get y)) (z.get y))
      (factorCost c*4*size p) :=
  bounded (n:=size p) (b:=Select.smallWidth p+1) (m:=2^Aligned.depthOf p) (p:=p) h pre x z h.localSize (local_size p) (by unfold size;exact Aligned.tape_width p) h.nearby

end

def farBlock (h : Aligned.Ready c p) (pre : Bool) (x : Wires A (Aligned.Views (2^p)))
    (z : Wires A (Control (Aligned.globalSlots p) p)) :
    Block (fun y => (globalPart p).test pre (streams (x.get y)) (z.get y))
      (factorCost c*65*2^p) :=
  (globalPart p).testBlock h pre x z le_rfl le_rfl le_rfl le_rfl (global_ledger h) h.distant

end Window

end Probes

end UnitaryQFT.Preprocessing.Wired
