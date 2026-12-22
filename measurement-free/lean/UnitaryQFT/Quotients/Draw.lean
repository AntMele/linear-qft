import UnitaryQFT.Quotients.Repeat

/-! An independent uniform repetition count is used for each marked row. Averaging over the unused counts has no effect. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Quotients

variable {g p l k m n d s r a b i j K H q w J : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}
open Select


open Drawing Replicate Sampling

abbrev Draw (m p : ℕ) := Ledger m p p × (Fin m → Word (p+5))
def draw (x : Draw m p) : Ledger m (p+5) p := (x.1.1,fun i => (x.2 i,(x.1.2 i).2))
def drawPins (m p : ℕ) := joinOrder (pins m p p) (arr (wordOrder (p+5)) m)

def drawCode (m p : ℕ) :
    Code (draw (m:=m) (p:=p)) (6*(m+m*((p+5)+(5*p+1+(2*p+1))))) := by
  let z := Wires.root (Draw m p)
  let a := Wires.array fun i : Fin m => (z.snd.idx i).pair (z.fst.snd.idx i).snd
  exact (z.fst.fst.pair a).read (pins m (p+5) p)

noncomputable def target (x : Ledger m p p) :=
  ∏ i, if x.1 i then approx (x.2 i).2 / 2^(p+5) else 1

theorem expectation_draw (x : Ledger m p p) :
    avg (fun z => terms (draw (x,z))) = target x := by
  let f := fun (i : Fin m) (t : Word (p+5)) => if x.1 i then piece (x.2 i).2 t else 1
  refine (Lottery.avg_prod (X:=fun _ => Word (p+5)) f).trans ?_
  refine prod_congr rfl fun i _ => ?_
  cases hi : x.1 i <;> simp only [f,hi,Bool.false_eq_true,ite_true,ite_false,avg_constant,
    average_piece]

def drawCost (c : Compact.Machine) (J : ℕ) := expense c J+1000*J*64

theorem draw_linear (c : Compact.Machine) (h : Ready m p J) :
    9 * (6*(m+m*((p+5)+(5*p+1+(2*p+1))))) + expense c J * 2^p +
      (m+m*((p+5)+(5*p+1+(2*p+1)))) + 9 * (m*(p+5)) ≤ drawCost c J * 2^p := by
  have hh := room_le h
  unfold drawCost
  ring_nf at hh ⊢
  omega

def drawAll (c : Compact.Machine) (h : Ready m p J) :
    Wide.Net (target (m:=m) (p:=p)) (1/2^limit p) (drawCost c J * 2^p) :=
  ((Tiles.mean (Tiles.address (repeatTests c h) (pins _ _ _) (drawCode m p))
    (arr (wordOrder _) m)).same expectation_draw).bound le_rfl (draw_linear c h)

end Quotients

end UnitaryQFT.Preprocessing.Wired
