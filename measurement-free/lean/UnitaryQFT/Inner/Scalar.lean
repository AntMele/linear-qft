import UnitaryQFT.Inner.Config

/-! A dyadic threshold realizes a real scalar on the zero block. One more threshold bit halves the absolute rounding error. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Inner

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {n s b g k d : ℕ}
    {u : Circuit A} {U : Sq A}


open LinearQFT.Compiler

def attenuate (A : Type) [Reg A] (s k : ℕ) :=
  mean s (right (compare s false true k.testBit) A)

omit [Fintype A] [DecidableEq A] in
theorem attenuate_size (A : Type) [Reg A] (s k : ℕ) :
    Size (attenuate A s k) (450*s+65) :=
  (mean_size ((compare_size s false true k.testBit).right A)).mono (by omega)

theorem attenuate_has (A : Type) [Reg A] [Fintype A] [DecidableEq A] (hk : k < 2^s) :
    Has (attenuate A s k) (diagonal fun _ => (Sign.estimate s k:ℂ)) := by
  have hh : Has (compare s false true k.testBit) (diagonal (Sign.flip (w:=s) k)) := by
    convert compare_has false true k.testBit hk (fun _ _ => rfl) using 1
    congr 1
    funext y
    by_cases h : y.val < k <;> simp [h,Amplifier.initial,Sign.flip,Amplifier.sign]
  convert mean_has (hh.rightD A) using 1
  congr 1
  funext x
  rw [Sign.flip_sum hk.le]
  field_simp

theorem scalar_exists {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) (s : ℕ) :
    ∃ k < 2^s, |Sign.estimate s k| ≤ 1 ∧ |Sign.estimate s k-x| ≤ 2/(2:ℝ)^s := by
  have he := Sign.rounded (show |x| ≤ 1 by rw [abs_of_nonneg hx]; exact hu.le) s
  have hk : Sign.round s x < 2^s := by
    apply Nat.floor_lt (by positivity : 0 ≤ (x+1)*(2:ℝ)^s/2) |>.mpr
    push_cast
    nlinarith [show 0 < (2:ℝ)^s by positivity]
  refine ⟨_,hk,?_,he.2⟩
  have h : (Sign.round s x:ℝ) ≤ 2^s := by exact_mod_cast he.1
  rw [Sign.estimate,abs_le]
  constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α:=ℝ) (Sign.round s x)]

omit [Fintype A] [DecidableEq A] in
theorem entry_small (h : Has u U) (e : Pos A ≃ Fin n) (x y : A) :
    ‖U x y‖ ≤ 1 := by
  rw [←h.compile e,submatrix_apply]
  exact (entry_le_op _ _ _).trans (iso_op_le (run_iso _))

end Inner

end UnitaryQFT.Preprocessing.Wired
