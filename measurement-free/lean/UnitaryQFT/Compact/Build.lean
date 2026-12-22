import UnitaryQFT.Compact.Machine

/-! Both programs use the same upper bound. The cost includes padding to the initial width and copying the replies back to the original input slots. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Compact

open BitPlans Encoder LinearQFT.Decoder
variable {m n d b k i w : ℕ}

variable {a : Ports m n d} {x : Marks m} {R : ℝ}

open LinearQFT.Expanders


open Code

namespace Machine
variable (c : Machine)

def bill (m n w : ℕ) := 8*c.net.charge (c.bottom n+c.gap m n) w

def forward (m n w : ℕ) :
    Code (c.shrink (m:=m) (w:=w) n) (c.bill m n w) := by
  let f := padCode m (c.startSize m n) w
  let g := c.net.packCode w (c.bottom n) (c.gap m n)
  refine (f.thenDo (order (c.startSize m n) w) g).weaken ?_
  have h := c.net.base_charge (c.bottom n+c.gap m n) w
  unfold bill startSize
  omega

def reverse (m n w : ℕ) :
    Code (c.expand (b:=w) m n) (c.bill m n w) := by
  let f := (liftCode m (c.startSize m n)).pre (r:=fun j => Sum.inr (Sum.inl j))
    (u:=@Prod.fst (Marks m) (Words (c.size n) w)) (fun _ _ => rfl) (lineOrder m)
  let t := read (r:=fun j => Sum.inr (Sum.inr j))
    (f:=@Prod.snd (Marks m) (Words (c.size n) w)) (fun _ _ => rfl) ((Index.fin _).bits w)
  let g := c.net.replyCode w (c.bottom n) (c.gap m n)
  let v := (f.both t).thenDo (joinOrder (lineOrder (c.startSize m n))
    ((Index.fin (c.size n)).bits w)) g
  refine (v.thenDo ((Index.fin (c.startSize m n)).bits w) (cutCode (c.first m n) w)).weaken ?_
  have h := c.net.base_charge (c.bottom n+c.gap m n) w
  have hm := c.first m n
  have hn := c.second m n
  have hw := Nat.mul_le_mul_right w hm
  have hz := Nat.mul_le_mul_right w hn
  simp only [Index.fin]
  unfold bill
  change 6*(c.startSize m n + c.startSize m n*w) ≤ _ at h
  omega

end Machine

end Compact

end UnitaryQFT.Preprocessing.Wired
