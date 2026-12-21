import UnitaryQFT.Classical.Seed
import UnitaryQFT.Classical.NormTest
import UnitaryQFT.Classical.GateUnitary
import UnitaryQFT.Quantum.Amplification

/-! The two pairs of conjugate embeddings of the exact simulation ring.
Changing the sign of the eighth root changes H to -H and T to T^5.
This gives a second contraction estimate without invoking any rounding. -/

namespace UnitaryQFT.Preprocessing.Exact.Coeff
open LinearQFT

def twist (x : Coeff) : Coeff := ⟨x.a,-x.b,x.c,-x.d⟩

theorem twist_add (x y : Coeff) : (x.add y).twist = x.twist.add y.twist := by
  simp [add,twist,add_comm]

theorem twist_neg (x : Coeff) : x.neg.twist = x.twist.neg := by
  simp [neg,twist]

theorem twist_scale (x : Coeff) (j : ℕ) : (x.scale j).twist = x.twist.scale j := by
  simp [scale,twist]

theorem twist_reflect (x : Coeff) : x.reflect.twist = x.twist.reflect := by
  simp [reflect,twist]

theorem twist_times (x y : Coeff) : (x.times y).twist = x.twist.times y.twist := by
  simp only [twist,times]
  congr 1 <;> ring

theorem twist_one : one.twist = one := by simp [one,twist]
theorem twist_zero : zero.twist = zero := by simp [zero,twist]
theorem twist_three : three.twist = three := by simp [three,twist]
theorem twist_H : H.twist = H.neg := by simp [H,twist,neg]
theorem twist_T : T.twist = T.neg := by simp [T,twist,neg]

theorem fourth : ζ^4 = -1 := by
  rw [ζ,←Complex.exp_nat_mul,show (↑(4:ℕ) : ℂ) * (Real.pi * Complex.I/4) =
    Real.pi * Complex.I by push_cast; ring,Complex.exp_pi_mul_I]

theorem square : ζ^2 = Complex.I := by
  rw [ζ,←Complex.exp_nat_mul,show (↑(2:ℕ) : ℂ) * (Real.pi * Complex.I/4) =
    Real.pi / 2 * Complex.I by push_cast; ring,Complex.exp_pi_div_two_mul_I]

theorem unit : ‖ζ‖ = 1 := by
  have h := congrArg norm square
  rw [norm_pow,Complex.norm_I] at h
  nlinarith [norm_nonneg ζ]

/-- Every embedding has modulus at most one. The other two embeddings
are the ordinary complex conjugates of the ones used here. -/
def Disk (x : Coeff) (d : ℕ) : Prop :=
  ‖x.val d‖ ≤ 1 ∧ ‖x.twist.val d‖ ≤ 1

end UnitaryQFT.Preprocessing.Exact.Coeff

namespace UnitaryQFT.Preprocessing.Seed
open LinearQFT Matrix Exact Exact.Coeff
variable {n : ℕ}

private def alt : List (Gate n) → List (Gate n)
  | [] => []
  | .H i :: gs => .H i :: alt gs
  | .T i :: gs => .T i :: .T i :: .T i :: .T i :: .T i :: alt gs
  | .CNOT i j h :: gs => .CNOT i j h :: alt gs

private def sign : List (Gate n) → ℂ
  | [] => 1
  | .H _ :: gs => -sign gs
  | .T _ :: gs | .CNOT _ _ _ :: gs => sign gs

private theorem abs_sign (gs : List (Gate n)) : ‖sign gs‖ = 1 := by
  induction gs with
  | nil => simp [sign]
  | cons g gs ih => cases g <;> simp [sign,ih]

private theorem twisted_entry (gs : List (Gate n)) (x y : Fin n → Bool) :
    (eval gs x y).twist.val gs.length = sign gs * run (alt gs) x y := by
  unfold eval
  induction gs generalizing y with
  | nil =>
    by_cases h : x = y <;>
      simp [simulate,same_iff,twist_one,twist_zero,val_zero,val_one,alt,sign,run,h]
  | cons g gs ih =>
    cases g with
    | H i =>
      rw [alt,sign,had_step]
      cases hi : y i <;>
        simp only [simulate,hi,List.length_cons,Bool.false_eq_true,if_false,if_true,
          twist_times,twist_H,twist_add,twist_neg,val_times,val_add,val_neg,val_H,ih] <;>
        simp [sc] <;> ring
    | T i =>
      have hz : Complex.exp (Real.pi * Complex.I/4)^4 = -1 := fourth
      cases hi : y i <;> simp [sign,alt,phase_step,simulate,hi,twist_times,twist_T,
        twist_scale,val_times,val_neg,val_T,val_scale_one,ih]
      linear_combination -(sign gs * run (alt gs) x y * Complex.exp (Real.pi * Complex.I/4))*hz
    | CNOT i j h =>
      simp [sign,alt,simulate,twist_scale,val_scale_one,ih,cnot_step]

theorem disk (gs : List (Gate n)) (x y : Fin n → Bool) :
    (eval gs x y).Disk gs.length := by
  rw [Disk,correct,twisted_entry,norm_mul,abs_sign,one_mul]
  exact ⟨(entry_le_op _ x y).trans (iso_op_le (run_iso _)),
    (entry_le_op _ x y).trans (iso_op_le (run_iso _))⟩

end UnitaryQFT.Preprocessing.Seed
