import UnitaryQFT.Probes.Effect

/-! Each row carries a window, its copy index and the original multiplicity. The circuit uses only the last two fields and the row flag to decide which slots to test. -/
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


abbrev Sheet (n d p : ℕ) (A : Type) := Tray n p A × Tape n d (Label p)
abbrev Data (d p w : ℕ) := Views w × Control (2^d) p

def sheetPins (n d p w : ℕ) := joinOrder
  (Replicate.pinOrder ((Replicate.Codec.plain p).prod (fieldCodec w)) n p)
  (arr (arr (labelPins p) (2^d)) n)
def dataPins (d p w : ℕ) := joinOrder (fieldCodec w).pins (ctrlPins (2^d) p)

def controls (x : Sheet n d p A) (i : Fin n) : Control (2^d) p :=
  (fun j => live (Aligned.line x.1 i) j,x.2 i)
def view (x : Sheet n d p A) (i : Fin n) := (x.1.2 i).2.2
def layout (x : Sheet n d p (Views w)) (i : Fin n) : Data d p w :=
  (view x i,controls x i)

def localPins (n d p : ℕ) := arr (ctrlPins (2^d) p) n

variable [Reg A] [Fintype A] [DecidableEq A]

def enabled (i : Fin n) (p : ℕ) (j : Fin (2^d)) :
    Code (fun z : Sheet n d p A => (controls z i).1 j) (51000*(p+d+1)) := by
  let r := Wires.root (Sheet n d p A)
  let t := r.fst.snd.idx i
  let v := t.snd.fst
  let u := (r.fst.fst.idx i).pair (t.fst.pair (v.pair v))
  exact (u.project (linePins (Replicate.Codec.plain p) p) (liveCode p j)).weaken (by omega)

def controlCode (p d : ℕ) (i : Fin n) :
    Code (fun z : Sheet n d p A => controls z i) (500000*2^d*(p+d+1)) := by
  let u := Code.gather (Index.fin _) boolOrder (v:=fun j (z : Sheet n d p A) =>
    (controls z i).1 j) (enabled i p)
  let tags := ((Wires.root (Sheet n d p A)).snd.idx i).read (arr (labelPins p) (2^d))
  exact (u.both tags).weaken (by simp only [Index.fin];ring_nf;omega)

def layoutCost (d p w : ℕ) := 18*w+500000*2^d*(p+d+1)
def layoutCode (p d w : ℕ) (i : Fin n) :
    Code (fun z : Sheet n d p (Views w) => layout z i) (layoutCost d p w) := by
  let u := ((Wires.root (Sheet n d p (Views w))).fst.snd.idx i).snd.snd
  exact ((u.read (fieldCodec w).pins).both (controlCode p d i)).weaken (by unfold layoutCost;omega)

end Panels

end UnitaryQFT.Preprocessing.Wired
