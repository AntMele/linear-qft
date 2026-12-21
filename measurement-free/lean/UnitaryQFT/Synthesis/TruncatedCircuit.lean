import UnitaryQFT.Synthesis.RetainedBits
import UnitaryQFT.Synthesis.GradientCircuit

/-! A recursive circuit for the truncated transform. The bit reversal is
charged once at the end, so each recursive step has constant cost for
fixed w. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT LinearQFT.Circuit Finset Matrix Subword

variable {p w : ℕ}

def split (p : ℕ) : Bool × Bits p ≃ Bits (p+1) :=
  Fin.snocEquiv (fun _ => Bool)

theorem split_bit (x : Bool × Bits p) (j : Fin p) :
    split p x j.castSucc = x.2 j := Fin.snoc_castSucc (α := fun _ => Bool) x.1 x.2 j

theorem split_last (x : Bool × Bits p) :
    split p x (Fin.last p) = x.1 := Fin.snoc_last (α := fun _ => Bool) x.1 x.2

theorem split_wire (p : ℕ) : Wiring (split p) := by
  rintro ⟨i,u⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact ⟨Sum.inl (),fun x => split_last x⟩
  · exact ⟨Sum.inr (j,()),fun x => split_bit x j⟩

theorem split_band (x : Bool × Bits p) (j : ℕ) (hj : j ≤ p) :
    band w j (split p x) = band w j x.2 := by
  refine sum_congr rfl fun i hi => ?_
  have h := (mem_Ico.mp hi).2.trans_le hj
  rw [low,dif_pos (by omega),low,dif_pos h]
  rw [show split p x ⟨i,by omega⟩ = x.2 ⟨i,h⟩ from split_bit x ⟨i,h⟩]

def stage (w p : ℕ) : Sq (Bool × Bits p) :=
  Matrix.diagonal fun x => if x.1 then χ (band w p x.2) else 1

def forward (w p : ℕ) : Sq (Bits p) :=
  Matrix.of fun y x => sc p * ∏ j : Fin p,
    if y j then χ (band w j x) * (if x j then -1 else 1) else 1

theorem one_step (w p : ℕ) :
    (forward w (p+1)).submatrix (split p) (split p) =
      onRight Bool (forward w p) * stage w p * onLeft hadamard (Bits p) := by
  ext ⟨a,y⟩ ⟨b,x⟩
  rw [submatrix_apply, Matrix.mul_apply,Fintype.sum_prod_type,forward,of_apply,
    Fin.prod_univ_castSucc,sc_add]
  simp only [stage,Matrix.mul_diagonal,onRight_apply,onLeft_apply,
    ite_mul,mul_ite,mul_zero,zero_mul,Finset.sum_ite_eq',
    mem_univ,if_true,split_last,split_bit,Fin.coe_castSucc,
    Fin.val_last,split_band _ _ le_rfl,forward,Matrix.of_apply]
  simp_rw [show ∀ j : Fin p, band w j.val (split p (b,x)) = band w j.val x from
    fun j => split_band _ _ j.isLt.le]
  cases a <;> cases b <;> simp [LinearQFT.hadamard] <;> ring

def reversed (p : ℕ) : Word p ≃ Bits p :=
  (bitsEquiv p).trans (Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool))

theorem reverse_wire (p : ℕ) : Wiring (reversed p) := by
  rintro ⟨i,u⟩
  exact ⟨i.rev,fun _ => rfl⟩

theorem truncated_eq (p : ℕ) (hw : 0 < w) :
    truncated p w = (forward w p).submatrix (reversed p) (bitsEquiv p) := by
  ext x y
  simp only [truncated,of_apply,productState,submatrix_apply,forward,retained hw]
  rfl

end UnitaryQFT.Readout
