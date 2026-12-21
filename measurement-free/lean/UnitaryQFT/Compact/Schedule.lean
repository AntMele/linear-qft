import UnitaryQFT.Compact.Round

/-! The recursion computes only the routing bits. It does not move the records at each step. -/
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


open Code

def price (d b : ℕ) := 2040 + loadCost d b + (d+1)*testPrice d + 2050*d

theorem one_round (hm : n ≤ m) :
    m*d+m+roundCost m n d b+
      (m*d+m*d+(6*(m*d)+7*m)+m*d*(9*(6+6+99)+7)) ≤ m*price d b := by
  unfold price roundCost
  ring_nf
  omega

def routing (a : Ports m n d) (b : ℕ) (h : Valid a b R) (k : ℕ) :
    Code (paths a k) (m*price d b*(k+1)) := by
  induction k with
  | zero =>
    let z := read (r:=fun _ => Sum.inl false)
      (f:=paths a 0) (by intro x e; rfl) (flags (edgeOrder m d))
    refine z.weaken ?_
    change 6*(m*d) ≤ m*price d b*1
    unfold price; ring_nf; omega
  | succ k ih =>
    let u := flags (edgeOrder m d)
    let v := flags (Index.fin m)
    let s := read (reads_left (Edges m d) (Marks m)) u
    let t := ih.pre (reads_right (Edges m d) (Marks m)) v
    let f := (s.both t).thenDo (joinOrder u u) (unite m d)
    let c := (jobCode a b h).thenDo (joinOrder u v) f
    refine (c.same (v:=paths a (k+1)) (by intro x; rfl)).weaken ?_
    have hb := one_round (d:=d) (b:=b) h.fewer
    change m*d+m+roundCost m n d b+
      (m*d+m*d+(6*(m*d)+(7*m+m*price d b*(k+1)))+m*d*(9*(6+6+99)+7))
        ≤ m*price d b*(k+1+1)
    rw [mul_add (m*price d b) (k+1) 1,mul_one]
    omega

end Compact

end UnitaryQFT.Preprocessing.Wired
