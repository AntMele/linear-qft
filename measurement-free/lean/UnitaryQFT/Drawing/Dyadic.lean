import UnitaryQFT.Drawing.Choose
import UnitaryQFT.Layer.Scalar

/-! Three integer cutoffs suffice to multiply a zero block by a small complex dyadic. They specify the four possible quarter turns of the sampling register. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Drawing

open BitPlans BitPlans.Code Strips Gather Replicate Digits Sampling
variable {A B D I : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {m n b a d i k p w g s t j h : ℕ}


open Calibration
variable {z : Gaussian}

def cuts (z : Gaussian) (w : ℕ) : Cuts :=
  ⟨((2:ℤ)^w+2*z.re).toNat,2*2^w,(3*(2:ℤ)^w+2*z.im).toNat⟩

theorem coords (hz : ‖z.val w‖ ≤ 1/4) :
    4*|z.re| ≤ (2:ℤ)^w ∧ 4*|z.im| ≤ (2:ℤ)^w := by
  have hh (u : ℤ) (hu : |(u:ℝ)/2^w| ≤ 1/4) : 4*|u| ≤ (2:ℤ)^w := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^w),div_le_div_iff₀
      (by positivity) (by positivity)] at hu
    have hh : (4:ℝ)*|(u:ℝ)| ≤ 2^w := by linarith
    exact_mod_cast hh
  exact ⟨hh _ (by rw [←Gaussian.val_re];exact (Complex.abs_re_le_norm _).trans hz),
    hh _ (by rw [←Gaussian.val_im];exact (Complex.abs_im_le_norm _).trans hz)⟩

theorem cuts_ok (hz : ‖z.val w‖ ≤ 1/4) : (cuts z w).Valid (w+2) ∧
    (cuts z w).re = 4*z.re ∧ (cuts z w).im (w+2) = 4*z.im := by
  obtain ⟨hr,hi⟩ := coords hz
  have he : (2:ℤ)^w = (↑(2^w:ℕ):ℤ) := by simp
  have := le_abs_self z.re
  have := neg_le_abs z.re
  have := le_abs_self z.im
  have := neg_le_abs z.im
  simp only [Cuts.Valid,Cuts.re,Cuts.im,cuts,pow_add,pow_two]
  omega

theorem cut_value (hz : ‖z.val w‖ ≤ 1/4) : (cuts z w).val (w+2) = z.val w := by
  obtain ⟨h,hr,hi⟩ := cuts_ok hz
  rw [h.value,hr,hi,Gaussian.val,Gaussian.num,pow_add]
  push_cast
  ring

def dyadic (A : Type) [Reg A] [Fintype A] [DecidableEq A] (z : Gaussian) (w : ℕ)
    (hz : ‖z.val w‖ ≤ 1/4) :
    Block (fun _ : A => z.val w) (2100000*(w+3)) := by
  let c := Layer.tune (cuts z w) (w+2)
  refine ⟨hide (wordOrder (w+2)) (right c A),?_,?_⟩
  · have hh := ((Layer.tune_has (cuts_ok hz).1).right A).hide (wordOrder (w+2))
    convert hh using 1
    ext x y
    simp [onRight_apply,Layer.scalar_entry,cut_value hz,diagonal_apply]
  · exact (((Layer.tune_size _ _).right A).hide (wordOrder _)).mono (by omega)

end Drawing

end UnitaryQFT.Preprocessing.Wired
