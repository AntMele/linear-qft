import UnitaryQFT.BitPlans.Addition

/-! The counter adds a fixed weight for each set bit, using the requested word width. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace BitPlans

variable {A B D I : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [Fintype I] [DecidableEq I]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {a b d n m k s : ℕ} {f : A → B} {g : A → D} {h : B → D}

namespace Code

def flags (i : Index I) : Pos (I → Bool) ≃ Fin i.count :=
  (Equiv.prodPUnit I).trans i.name.symm

def selectWeight (s w : ℕ) {A : Type} [Reg A] (p : Pos A) : Read A (Word s) :=
  fun j => if w.testBit (j:Fin s).val then .inr p else .inl false

omit [Fintype A] [DecidableEq A] in
theorem selects (s w : ℕ) (p : Pos A) :
    Reads (selectWeight s w p) (fun x : A => if atBit x p then (w : Word s) else 0) := by
  intro x j
  change Fin s at j
  cases h : atBit x p <;> cases ht : w.testBit j.val <;>
    simp [selectWeight,h,ht,bit_cast w j.isLt]

def wt (x : I → Bool) := (univ.filter fun i => x i = true).card

def weighted (i : Index I) (s w : ℕ) :
    Code (fun x : I → Bool => ((w*wt x : ℕ) : Word s)) (i.count*(133*s+1)+7*s) := by
  let r : I → Read (I → Bool) (Word s) := fun j => selectWeight s w (j,())
  have hr (j : I) : Reads (r j) (fun x => if x j then (w : Word s) else 0) :=
    selects s w (A:=I → Bool) (j,())
  refine (sumRead i hr).same ?_
  intro x
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_mul,mul_comm]
  rfl

def count (i : Index I) (s : ℕ) :
    Code (fun x : I → Bool => (wt x : Word s)) (i.count*(133*s+1)+7*s) :=
  (weighted i s 1).same (by intro x; simp)

def few (i : Index I) (s t : ℕ) (hi : i.count < 2 ^ s) :
    Code (fun x : I → Bool => decide (wt x ≤ t)) (i.count*(133*s+1)+8*s+34000*(s+1)) := by
  refine (((count i s).thenDo (wordOrder s) (leConst s t)).same
    (v:=fun x => decide (wt x ≤ t)) ?_).weaken (by omega)
  intro x
  have he : wt x ≤ i.count := (card_filter_le _ _).trans_eq (card_univ.trans i.card)
  rw [ZMod.val_natCast_of_lt (he.trans_lt hi)]

def toWord (i : Index I) :
    Code (fun x : I → Bool => (bitsEquiv i.count).symm fun j => x (i.name j)) (6*i.count) :=
  read (r:=fun j => .inr (i.name j,())) (fun _ j =>
    congrFun ((bitsEquiv _).apply_symm_apply _) j) (wordOrder i.count)

def allOff (i : Index I) :
    Code (fun x : I → Bool => decide (∀ j, x j = false)) (34100*(i.count+1)) := by
  refine (((toWord i).thenDo (wordOrder i.count) (isZero i.count)).same
    (v:=fun x => decide (∀ j, x j = false)) ?_).weaken (by omega)
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,Equiv.symm_apply_eq]
  rw [funext_iff,←i.name.forall_congr_right]
  simp [bitsEquiv_apply,bit_zero]

end Code

end BitPlans

end UnitaryQFT.Preprocessing.Wired
