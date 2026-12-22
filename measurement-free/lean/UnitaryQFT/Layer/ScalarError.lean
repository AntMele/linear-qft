import UnitaryQFT.Layer.Bound

/-! Cancel an overall scalar with a diagonal circuit. The error estimates use only the operator norms of the ideal factors. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Layer

open Twirl
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {c t : Circuit A} {U X Y : Sq A} {a b k n p r s w g : ℕ} {d e : ℝ}

open Shifts


variable {z y : ℂ}

omit [Reg A] in
theorem scaled_le (h : IsIso X) (hz : ‖z‖ ≤ 1) : ‖z • X‖ ≤ 1 := by
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (iso_op_le h)).trans hz

omit [Reg A] in
theorem mul_constant (y z : ℂ) (X : Sq A) :
    (diagonal fun _ => y) * (z • X) = (y*z) • X := by
  ext i j
  rw [diagonal_mul,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem Close.scale (hc : Close c (z • X) d) (hi : IsIso X) (hz : ‖z‖ ≤ 1)
    (ht : Close t (diagonal fun _ => y) e) :
    Close (Wired.seq c t) ((y*z) • X) (d+e) := by
  rw [←mul_constant]
  exact hc.seq ht (scaled_le hi hz)

theorem Close.cancel (hc : Close c (z • X) d) (hi : IsIso X) (hz : ‖z‖ ≤ 1) (hn : z ≠ 0)
    (ht : Inner.Approx t (fun _ => y/z) e) :
    Close (Wired.seq c t) (y • X) (d+e) := by
  simpa only [div_mul_cancel₀ _ hn] using hc.scale hi hz (of_diagonal ht)

theorem Close.change (hc : Close c (z • X) d) (hi : IsIso X) (h : ‖z-y‖ ≤ e) :
    Close c (y • X) (d+e) := by
  obtain ⟨V,hv,he⟩ := hc
  refine ⟨V,hv,(norm_sub_le_norm_sub_add_norm_sub V (z • X) (y • X)).trans (add_le_add he ?_)⟩
  rw [←sub_smul,norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (iso_op_le hi)).trans h

theorem Close.amplify (hc : Close c ((2:ℂ)⁻¹ • X) d) (hi : IsIso X) (f : Pos A ≃ Fin b) :
    Close (amplifyList f c) X (10*d) := by
  obtain ⟨V,hv,he⟩ := hc
  have hh : ‖(2:ℂ)⁻¹ • X‖ ≤ 1/2 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (iso_op_le hi)).trans (by norm_num)
  refine ⟨_,hv.amplifyList f,?_⟩
  have hu := cubic_error (contract hv) hh
  rw [cubic_half hi] at hu
  exact hu.trans (by gcongr)

end Layer

end UnitaryQFT.Preprocessing.Wired
