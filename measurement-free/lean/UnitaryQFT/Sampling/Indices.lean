import UnitaryQFT.Sampling.Weights

/-! The ordered strings of p-bit indices give the multiplicity in the inverse series, including the empty range when the power is zero. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Sampling

open Digits Inverse Calibration Recenter Reciprocal
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}

def validIndices (m : ℕ) (u : Choices k p) :=
  (∀ i, (u i).val < m) ∧ Monotone (fun i => (u i).val)

def intoOrdered (m : ℕ) (u : { u : Choices k p // validIndices m u }) : Inverse.Ordered m k :=
  ⟨fun i => ⟨(u.val i).val,u.property.1 i⟩,fun _ _ hij => u.property.2 hij⟩

def strings (k : ℕ) (hm : m ≤ 2^p) :
    { u : Choices k p // validIndices m u } ≃ Inverse.Ordered m k where
  toFun := intoOrdered m
  invFun z := ⟨fun i => ↑(z.val i).val,by
    have hl (i : Fin k) := lt_of_lt_of_le (z.val i).isLt hm
    simp only [validIndices,ZMod.val_natCast,Nat.mod_eq_of_lt (hl _)]
    exact ⟨fun i => (z.val i).isLt,fun _ _ hij => z.property _ _ hij⟩⟩
  left_inv z := by
    refine Subtype.ext (funext fun i => ?_)
    exact ZMod.natCast_zmod_val (z.val i)
  right_inv z := by
    refine Subtype.ext (funext fun i => Fin.ext ?_)
    change ((↑(z.val i).val : Word p)).val = _
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt ((z.val i).isLt.trans_le hm)]

open scoped Classical

theorem index_sum (hm : m ≤ 2^p) (k : ℕ) (x : ℂ) :
    (∑ z : Choices k p, if validIndices m z then x else 0) =
      ∑ _ : Inverse.Ordered m k, x := by
  rw [←sum_filter,sum_subtype _ (p:=validIndices m) (fun _ => by simp)]
  exact (strings k hm).sum_comp (fun _ => x)

theorem index_avg (hm : m ≤ 2^p) (k : ℕ) (x : ℂ) :
    avg (fun z : Choices k p => if validIndices m z then x else 0) =
      (∑ _ : Inverse.Ordered m k, x)/2^(p*k) := by
  rw [avg,index_sum hm,choices_card,Nat.cast_pow,Nat.cast_ofNat]

end Sampling

end UnitaryQFT.Preprocessing.Wired
