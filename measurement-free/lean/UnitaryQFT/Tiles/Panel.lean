import UnitaryQFT.Tiles.Key

/-! Compute the flags and keys separately, apply all product phases in batches, then average the independent coins for each row. -/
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

abbrev ListMark (m p q : ℕ) := Fin m → Mark p q
abbrev Panel (m p q : ℕ) := ListMark m p q × (Fin m → Coin q)

def pointCodec (p q : ℕ) : Replicate.Codec (Point p q) (q+(1+(p+q))) :=
  (Replicate.Codec.plain q).prod (bitCodec.prod
    ((Replicate.Codec.plain p).prod (Replicate.Codec.plain q)))

def markPins (m p q : ℕ) := Order.arr (joinOrder boolOrder (pointCodec p q).pins) m
def coinPins (m q : ℕ) :=
  Order.arr (joinOrder boolOrder (joinOrder (wordOrder q) (wordOrder q))) m

def locate (i : Fin m) (p q : ℕ) : Wires (Panel m p q) (Tap p q) :=
  let z := Wires.root (Panel m p q)
  (z.fst.idx i).pair (z.snd.idx i)

def gate (h : Shape p q b) (tail : Bool) (z : Wires A (Tap p q)) :
    Block (fun x => weight tail (z.get x)) (8000000*q) := by
  let c := z.fst.fst.flag.meet (minusCode tail z)
  exact ((Block.test (passCode h tail z)).prod (Block.sign c)).bound (by have := h.room;omega)

def cost (u : Correction.Settings) (k : ℕ) := k*(Wide.cost u+51000000)
variable {u : Correction.Settings}

noncomputable def target (tail : Bool) (x : ListMark m p q) :=
  ∏ i, kernel tail (x i)

theorem panel_mean (h : Shape p q b) (tail : Bool) (x : ListMark m p q) :
    avg (fun y : Fin m → Coin q =>
      (∏ i, weight tail (x i,y i)) * phases (fun i => key tail (x i,y i))) = target tail x := by
  unfold phases target
  simp only [←Finset.prod_mul_distrib]
  exact (Lottery.avg_prod (X:=fun _ : Fin m => Coin q) (fun i v => ticket tail (x i,v))).trans
    (Finset.prod_congr rfl fun i _ => kernel_mean h.even tail (x i))

theorem shape (hp : 16 ≤ p) : Shape p (Dyadic.wordWidth p) (Dyadic.exponent p+1) :=
  ⟨⟨Dyadic.word_even p,by omega,by have := Outer.word_bound p;omega,
    by have := (Dyadic.word_range p).2;have := Dyadic.room hp;omega⟩,
    by rw [pow_succ'];rfl⟩

def panel (f : Wide.Ready u p) (e : m*Dyadic.wordWidth p ≤ k*2^p) (tail : Bool) :
    Wide.Net (target (m:=m) (p:=p) (q:=Dyadic.wordWidth p) tail)
      (k*Correction.tol (Wide.divisor u) p) (cost u k * 2^p) := by
  let w := Dyadic.wordWidth p
  have hp := f.width_ok.large
  have h := shape hp
  let s := joinOrder (markPins m p w) (coinPins m w)
  let a := Routing.product (m:=m) (fun j => gate h tail (locate j p w))
  let c := Code.gather (Index.fin m) (bothOrder (2*w)) (fun j => keyCode h tail (locate j p w))
  let v := address (generate f e) (pins m (2*w)) c
  let t := mean (attach a v s) (coinPins m w)
  refine Wide.Net.bound (Wide.Net.same t (panel_mean h tail)) le_rfl ?_
  simp only [Index.fin,cost,mul_add]
  have hw : 1 ≤ w := h.nonzero
  have hj : m ≤ m*w := Nat.le_mul_of_pos_right m hw
  change m*w ≤ _ at e
  dsimp only [w] at e hj ⊢
  ring_nf at e hj ⊢
  omega

end Tiles

end UnitaryQFT.Preprocessing.Wired
