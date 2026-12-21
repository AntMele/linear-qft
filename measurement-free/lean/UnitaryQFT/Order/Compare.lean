import UnitaryQFT.Compact.Bound
import UnitaryQFT.Decoder.Sort

/-! Compare two variable keys by widening them before subtraction. The high bit after adding the half modulus is the non-strict comparison. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Order

open BitPlans BitPlans.Code
variable {A B I : Type} [Reg A] [Reg B] [Fintype I] [DecidableEq I]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {n w q a b k t u : ℕ}


def resize (q w : ℕ) : Read (Word q) (Word w) :=
  fun i => if h : i.val < q then .inr ⟨i.val,h⟩ else .inl false

theorem widened (q w : ℕ) : Reads (resize q w) (fun x : Word q => (x.val : Word w)) := by
  intro x i
  change Fin w at i
  change bit (x.val : Word w) i.val = _
  rw [bit_cast _ i.isLt]
  by_cases h : i.val < q
  · simp only [resize,dif_pos h,Sum.elim_inr];rfl
  · simpa only [resize,dif_neg h,Sum.elim_inl] using bit_high x (not_lt.mp h)

def number (n : ℕ) (w : ℕ) (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Code (fun _ : A => (n : Word w)) (6*w) :=
  read (r:=fun j => .inl (n.testBit j.val)) (fun _ j => bit_cast n j.isLt) (wordOrder w)

def before (q : ℕ) : Code (fun z : Word q × Word q => decide (z.1.val < z.2.val))
    (1200*(q+1)) := by
  let c := read (widened q (q+1)) (wordOrder (q+1))
  let x := c.pre (r:=fun j => Sum.inr (Sum.inl j)) (u:=@Prod.fst (Word q) (Word q))
    (fun _ _ => rfl) (wordOrder q)
  let y := c.pre (r:=fun j => Sum.inr (Sum.inr j)) (u:=@Prod.snd (Word q) (Word q))
    (fun _ _ => rfl) (wordOrder q)
  let s := (x.minus y).plus (number (2^q) (q+1) (Word q × Word q))
  let t := s.thenDo (wordOrder _) (wire (A:=Word (q+1)) (⟨q,by omega⟩ : Fin (q+1))).inv
  refine (t.same (v:=fun z => decide (z.1.val < z.2.val)) ?_).weaken (by omega)
  rintro ⟨l,r⟩
  change (!bit ((l.val : Word (q+1)) - (r.val : Word (q+1)) + (Nat.cast (2^q) : Word (q+1))) q) =
    decide (l.val < r.val)
  rw [show (l.val : Word (q+1)) - (r.val : Word (q+1)) + (Nat.cast (2^q) : Word (q+1)) =
    (l.val : Word (q+1)) + ((2^q-r.val : ℕ) : Word (q+1)) by
      rw [Nat.cast_sub (ZMod.val_lt r).le];ring,threshold_bit l (ZMod.val_lt r).le]
  apply Bool.eq_iff_iff.mpr
  simp

end Order

end UnitaryQFT.Preprocessing.Wired
