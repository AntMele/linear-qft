import UnitaryQFT.Unary.Mask

/-! The shorter mask is computed only once. The geometric sum of all intermediate lengths is less than twice the output length. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Unary

open BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u r a K P : ℕ}


def block (b : ℕ) (i : Fin (2^(b+1))) : Code (fun z : Half b => expand z i) 111 := by
  let a := wire (A:=Half b) (Sum.inl ())
  let e := wire (A:=Half b) (Sum.inr (paired i,()))
  by_cases hh : i.val < 2^b
  · exact (a.disj e).same (by intro z;rw [expand,if_pos hh];rfl)
  · exact ((a.meet e).weaken (by decide : 51 ≤ 111)).same (by intro z;rw [expand,if_neg hh];rfl)

def layer (b : ℕ) : Code (expand (b:=b)) (2^(b+1)*(9*111+7)) :=
  vector (Index.fin _) (v:=fun i z => expand z i) (block b)

def highBit (b : ℕ) : Code (fun x : Word (b+1) => bit x b) 6 :=
  Code.read (A:=Word (b+1)) (r:=fun _ => .inr (⟨b,by omega⟩ : Fin (b+1))) (fun _ _ => rfl) boolOrder

def mask : (b : ℕ) → Code (initial (b:=b)) (10000*2^b)
  | 0 => by
    refine (Code.read (r:=fun _ => Sum.inl false) (f:=initial (b:=0)) ?_
      (lineOrder (2^0))).weaken (by decide)
    rintro x ⟨i,u⟩
    change decide (i.val < x.val) = false
    have := ZMod.val_lt x
    simp [show x.val = 0 by omega]
  | b+1 => by
    let l := (mask b).pre (widened (b+1) b) (wordOrder b)
    let h := (highBit b).both l
    let y := h.thenDo (joinOrder boolOrder (lineOrder (2^b))) (layer b)
    exact (y.same step).weaken (by have := Nat.lt_two_pow_self (n:=b);rw [pow_succ];omega)

end Unary

end UnitaryQFT.Preprocessing.Wired
