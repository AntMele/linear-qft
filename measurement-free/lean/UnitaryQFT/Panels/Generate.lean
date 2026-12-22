import UnitaryQFT.Panels.Width

/-! Generate all the local tests and their distance counter from the same multiplicities and labels. The counter need only be read during the input pass. -/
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


def load (c : Machine) (x : Input c p) : Windows c p :=
  (prepare c (depthOf p) x.1.1 x.1.2,x.2)

def loadCost (c : Machine) := 49 + Aligned.charge c + c.ratio*144
def distanceCost (c : Machine) := loadCost c + c.ratio*100 + 70000000*(c.ratio*8+1)
def expense (c : Machine) := 9*loadCost c + testPrice c + c.ratio*100

def loadCode (h : Aligned.Ready c p) : Code (load (p:=p) c) (loadCost c*2^p) := by
  let r := Wires.root (Input c p)
  let a := r.fst.project (sourceOrder p) (Aligned.generate (w:=2*size p) c h.blocks (suitable p))
  let b := r.snd.read (tokenOrder c p)
  refine (a.both b).weaken ?_
  change 7*sourceWidth p+Aligned.charge c*2^p + 6*tokenWidth c p ≤ _
  have hx := source_le h
  have ht := token_le h
  unfold loadCost
  ring_nf at hx ht ⊢
  omega

def distanceCode (h : Aligned.Ready c p) :
    Code (fun x : Input c p => (↑(amount (load c x)):Word (counter p))) (distanceCost c*2^p) := by
  let u := (loadCode h).thenDo (panelPins c p) (amountCode _ _ _)
  refine u.weaken ?_
  change panelWidth c p + loadCost c * 2^p + amountCost _ _ p ≤ _
  have ht := amount_le h.blocks.positive (depth_le h) (ledger_width h)
  have he := panel_le h
  unfold distanceCost
  ring_nf at ht he ⊢
  omega

noncomputable def run (pre : Bool) (x : Input c p) := test pre (load c x)

def generate (h : Aligned.Ready c p) (pre : Bool) :
    Block (run (p:=p) (c:=c) pre) (expense c * 2^p) := by
  refine ((testBlock h pre).pull (panelPins c p) (loadCode h)).bound ?_
  change 9*(loadCost c*2^p)+testPrice c*2^p+panelWidth c p ≤ _
  have he := panel_le h
  unfold expense
  ring_nf at he ⊢
  omega

end Panels

end UnitaryQFT.Preprocessing.Wired
