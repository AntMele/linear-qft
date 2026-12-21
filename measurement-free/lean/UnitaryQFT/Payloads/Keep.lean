import UnitaryQFT.Pivots.Binary
import UnitaryQFT.Encoding.ControlIndex

/-! Aligning the leading bits is equivalent to clearing a suffix. Every row uses the same suffix mask. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Payloads

variable {I J R O K : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq O] [DecidableEq K]
  {n d m s a b l k t q : ℕ}


def kept (s : ℕ) (u : Word a) (j : Fin s) := decide (s-(u.val+1) ≤ j.val)

def keepCode (s a : ℕ) :
    Code (kept (a:=a) s) (s*(9*(34000*(a+1)+20)+7)) := by
  refine Code.vector (Index.fin s) (v:=fun i u => kept s u i) ?_
  intro i
  exact (Code.ltConst a (s-(i.val+1))).inv.same (by
    intro u; apply Bool.eq_iff_iff.mpr; simp [kept]; omega)

theorem high_bits (x : Word s) (h : k ≤ s) (j : Fin s) :
    bit (scaled s k (divideWord h x).1.val) j =
      (decide (s-k ≤ j.val) && bit x j) := by
  have he (n : ℕ) [NeZero n] (z : Fin n) : ((ZMod.finEquiv n) z).val = z.val := by
    cases n
    · exact (Fin.elim0 z)
    · rfl
  have hh (n : ℕ) [NeZero n] (z : ZMod n) : ((ZMod.finEquiv n).symm z).val = z.val := by
    rw [← he,RingEquiv.apply_symm_apply]
  have hv : (divideWord h x).1.val = x.val / 2^(s-k) := by
    simp [divideWord,finProdFinEquiv_symm_apply,he,Fin.divNat]
    exact congrArg (fun y => y / 2^(s-k)) (hh _ x)
  have heq : scaled s k (divideWord h x).1.val =
      ↑((x.val / 2^(s-k)) * 2^(s-k) : ℕ) := by simp [hv,scaled,mul_comm]
  rw [heq,bit_cast _ j.isLt,Nat.testBit_mul_two_pow,Nat.testBit_div_two_pow]
  by_cases hj : s-k ≤ j.val
  · simp [hj,bit,Nat.sub_add_cancel hj]
  · simp [hj]

abbrev Rows (K : Type) (s : ℕ) := Bool × (Fin s → Bool) × (K → Bool) × V K s

noncomputable def keepRows (x : Rows K s) : V K s := fun i =>
  (bitsEquiv s).symm fun j => (x.1 && x.2.1 j && !x.2.2.1 i) && bit (x.2.2.2 i) j

omit [Fintype K] [DecidableEq K] in
theorem clear (u : Word a) (b : K → Bool) (x : V K s) :
    keepRows (false,kept s u,b,x) = 0 := by
  funext i; apply (bitsEquiv s).injective; funext j
  rw [keepRows,Equiv.apply_symm_apply]; simp [bitsEquiv_apply,bit]

omit [Fintype K] in
theorem keep_spec (u : Word a) (h : u.val < s) (I : Finset K) (x : V K s) :
    keepRows (true,kept s u,bitSet I,x) = align s (forceZero I (Sparse.leading h x)) := by
  funext i; apply (bitsEquiv s).injective; funext j
  rw [keepRows,Equiv.apply_symm_apply,bitsEquiv_apply,align,forceZero]
  by_cases hi : i ∈ I
  · simp [bitSet,hi,scaled,bit]
  · simp [bitSet,hi,Sparse.leading,high_bits,kept]

end Payloads

end UnitaryQFT.Preprocessing.Wired
