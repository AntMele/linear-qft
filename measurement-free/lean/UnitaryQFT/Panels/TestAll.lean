import UnitaryQFT.Panels.Sum

/-! Testing all local windows uses linear space and a linear number of gates. The same bound applies on both sides of the comparison circuit. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Panels

open Probes BitPairs Aligned BitPlans BitPlans.Code Order Routing Drawing Compact
variable {p q b a w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf BitPairs.size Select.smallWidth Select.cutoff


abbrev Windows (c : Machine) (p : ℕ) :=
  Sheet (rows c (levelOf p)) (depthOf p) p (Views (2*size p))
def panelPins (c : Machine) (p : ℕ) :=
  sheetPins (rows c (levelOf p)) (depthOf p) p (2*size p)

def testPrice (c : Machine) := (50000000 + 4*Window.factorCost c)*(c.ratio*8)

theorem depth_le (h : Aligned.Ready c p) : depthOf p ≤ p := by
  have hh := h.localSize
  have he := depth_identity p
  omega

theorem test_row {v : ℕ} (h : 2 ≤ p) (hd : d ≤ p) (hv : 2^d*p ≤ v) (f : ℕ) :
    9*layoutCost d p (2*v) + f*4*v +
      ((2*v + (2*v + 2*v)) + (2^d + 2^d * (p+(p+(1+1))))) ≤
        (50000000+4*f)*v := by
  have hh : 2^d ≤ 2^d*p := Nat.le_mul_of_pos_right _ (by omega)
  have he := Nat.mul_le_mul_left (2^d) hd
  unfold layoutCost
  ring_nf at hv hh he ⊢
  omega

def singleBlock (h : Aligned.Ready c p) (pre : Bool) (i : Fin (rows c (levelOf p))) :
    Block (fun x : Windows c p =>
      (Window.localPart p).test pre (streams (view x i)) (controls x i))
        ((50000000 + 4*Window.factorCost c)*size p) := by
  let r := Wires.root (Data (depthOf p) p (2*size p))
  let a := Window.nearBlock h pre r.fst r.snd
  have ht : 2^depthOf p*p ≤ size p := by unfold size;exact tape_width p
  exact (a.pull (dataPins _ _ _) (layoutCode p (depthOf p) (2*size p) i)).bound
    (test_row h.blocks.positive (depth_le h) ht _)

def testBlock (h : Aligned.Ready c p) (pre : Bool) :
    Block (test (n:=rows c (levelOf p)) (d:=depthOf p) (p:=p) (w:=2*size p) pre)
      (testPrice c * 2^p) := by
  refine (Routing.product (f:=fun i (x : Windows c p) =>
    (Window.localPart p).test pre (streams (view x i)) (controls x i))
      (singleBlock h pre)).bound ?_
  rw [testPrice, mul_assoc (50000000+_),mul_left_comm]
  exact Nat.mul_le_mul_left _ (by unfold size; exact windows_width h)

end Panels

end UnitaryQFT.Preprocessing.Wired
