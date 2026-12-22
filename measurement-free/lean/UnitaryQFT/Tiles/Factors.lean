import UnitaryQFT.Tiles.Copies

/-! Given the two series lengths for every active row, multiply their factors and the leading terms without any intermediate measurements. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Tiles

open BitPlans Drawing Wide Inner
variable {q p l k m n d s r a b i j K H g w : ℕ} {δ ε : ℝ} {A B D I : Type}

open Crossing Sampling BitPlans.Code Routing Inverse
variable [Reg A] [Fintype A] [DecidableEq A]

open Select (slots)
abbrev Data (m p q : ℕ) := (Fin m → Bool) × Crossing.Rows m p q

def drawBits (p q : ℕ) := q+(1+(p+q))+(p+p)
def drawPins (p q : ℕ) := joinOrder (pointCodec p q).pins (bothOrder p)
def dataPins (m p q : ℕ) := joinOrder (lineOrder m) (Order.arr (drawPins p q) m)

def marked (z : Data m p q) : ListMark m p q := fun i => (z.1 i,(z.2 i).1)
def orders (v : Bool) (z : Data m p q) : Orders m p q :=
  (z.1,fun i => (if v then (z.2 i).2.2 else (z.2 i).2.1,(z.2 i).1))

def markedCode (m p q : ℕ) :
    Code (marked (m:=m) (p:=p) (q:=q)) (6*(m*(1+(q+(1+(p+q)))))) :=
  let z := Wires.root (Data m p q)
  (Wires.array (fun i => (z.fst.idx i).pair (z.snd.idx i).fst)).read (markPins m p q)

def ordersCode (v : Bool) (m p q : ℕ) :
    Code (orders (m:=m) (p:=p) (q:=q) v) (6*(m+m*(p+(q+(1+(p+q)))))) := by
  let z := Wires.root (Data m p q)
  let t (i : Fin m) := (z.snd.idx i).snd
  let l := Replicate.pinOrder (pointCodec p q) m p
  cases v
  · exact (z.fst.pair (Wires.array fun i => (t i).fst.pair (z.snd.idx i).fst)).read l
  · exact (z.fst.pair (Wires.array fun i => (t i).snd.pair (z.snd.idx i).fst)).read l

noncomputable def factors (c : Compact.Machine) (z : Data m p q) :=
  masses (marked z) * (tails c (orders false z) * conj (tails c (orders true z)))

theorem tails_norm (h : Shape p q b) (c : Compact.Machine) (x : Orders m p q) :
    ‖tails c x‖ ≤ 1 := target_norm h true _

theorem factors_eq (c : Compact.Machine) (z : Data m p q)
    (h : ∀ v, Replicate.total (orders v z) ≤ slots p) :
    factors c z = ∏ i, if z.1 i then Crossing.base (z.2 i) else 1 := by
  rw [factors,tails_eq c _ (h false),tails_eq c _ (h true),map_prod]
  simp only [masses,←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases he : z.1 i <;> simp [marked,orders,Replicate.amount,he,Crossing.base]

end Tiles

end UnitaryQFT.Preprocessing.Wired
