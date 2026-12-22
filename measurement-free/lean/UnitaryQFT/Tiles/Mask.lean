import UnitaryQFT.Tiles.Pulse

/-! Use a unary prefix to form the low bits of a register and the power of two marking the end of the prefix. -/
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

def prefixCode (h : q ≤ 2^b) :
    Code (fun z : Word b => (↑(2^z.val-1:ℕ) : Word q)) (10001*2^b+6*q) := by
  let f (z : Fin (2^b) → Bool) : Word q :=
    (Reg.enc (A:=Word q)).symm (fun i : Fin q => z ⟨i.val,i.isLt.trans_le h⟩)
  let r : Read (Fin (2^b) → Bool) (Word q) := fun i => Sum.inr (⟨i.val,i.isLt.trans_le h⟩,())
  have hr : Reads r f := by
    intro z i
    change (Reg.enc (A:=Word q)) ((Reg.enc (A:=Word q)).symm _) i = _
    rw [Equiv.apply_symm_apply];rfl
  refine (((Unary.mask b).map hr (lineOrder (2^b)) (wordOrder q)).same
    (v:=fun z => (↑(2^z.val-1:ℕ) : Word q)) ?_).weaken (by omega)
  intro x
  apply bit_ext
  intro i
  rw [hr,at_word,bit_cast _ i.isLt,Nat.testBit_two_pow_sub_one]
  rfl

def mergeOn (q : ℕ) : Code (fun z : Shift q =>
    (↑(z.1.val &&& z.2.val) : Word q)) (q*(9*51+14)) := by
  let r (i : Fin q) := Code.read (f:=fun z : Shift q => bit z.1 i.val)
    (r:=fun _ => Sum.inr (Sum.inl i)) (fun _ _ => rfl) boolOrder
  let t (i : Fin q) := Code.read (f:=fun z : Shift q => bit z.2 i.val)
    (r:=fun _ => Sum.inr (Sum.inr i)) (fun _ _ => rfl) boolOrder
  refine Order.assemble (wordOrder q) (n:=51) ?_
  intro i
  refine ((r i).meet (t i)).same ?_
  intro x
  rw [at_word,bit_cast _ i.isLt,Nat.testBit_and];rfl

@[inline] def lowCode {v : A → Word b} {x : A → Word q} (h : q ≤ 2^b)
    (c : Code v n) (d : Code x m) :
    Code (fun z => (↑(low (v z).val (x z)) : Word q)) (n+m+b+10001*2^b+500*q) := by
  let t := c.thenDo (wordOrder b) (prefixCode h)
  let a := (t.both d).thenDo (bothOrder q) (mergeOn q)
  refine (a.same (v:=fun z => (↑(low (v z).val (x z)) : Word q)) ?_).weaken (by omega)
  intro z
  apply bit_ext
  intro i
  rw [at_word,at_word,bit_cast _ i.isLt,bit_cast _ i.isLt,Nat.testBit_and,low,Nat.testBit_mod_two_pow]
  rw [←show ∀ x : Word q, bit x i.val = x.val.testBit i.val from fun _ => rfl]
  rw [bit_cast _ i.isLt,Nat.testBit_two_pow_sub_one]

@[inline] def powerCode {v : A → Word b} (h : q ≤ 2^b) (c : Code v n) :
    Code (fun z => (↑(2^(v z).val:ℕ) : Word q)) (n+b+10001*2^b+300*q+2) := by
  let a := (c.thenDo (wordOrder b) (prefixCode h)).plus (constant A q 1)
  refine (a.same (v:=fun z => (↑(2^(v z).val:ℕ) : Word q)) ?_).weaken (by omega)
  intro z
  rw [←Nat.cast_add,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]

end Tiles

end UnitaryQFT.Preprocessing.Wired
