import UnitaryQFT.Product.TransferSlice
import UnitaryQFT.Fourier.Kernel

/-! Identify the product law with the geometric kernel K of Appendix G.4.
The estimates in TransferMoment use translations directly and do not
require dividing by the sine of the displacement. -/
noncomputable section
namespace UnitaryQFT.Product.Transfer
open LinearQFT Finset Cyclic Cyclic.Sample Residual
open scoped Classical ComplexConjugate
variable {M p : ℕ} [NeZero M] {I : Type} [Fintype I] [DecidableEq I]

def center (M : ℕ) (u : Word (2*p)) (c : ℕ) (b : ℤ) :=
  ((M:ℝ)*c*u.val - b) / 2^(2*p)

theorem term_eq (u : Word (2*p)) (c : ℕ) (b : ℤ) (x v : ZMod M) :
    ZMod.stdAddChar (-x*v) * signal M u c b x =
      turn ((center M u c b - v.val)/M)^x.val := by
  have he : ZMod.stdAddChar (-x*v) = turn (-((x.val:ℝ) * v.val)/M) := by
    rw [show -x*v = ((-((x.val:ℤ)*v.val):ℤ) : ZMod M) by simp,
      ZMod.stdAddChar_apply,ZMod.toCircle_intCast,turn,phase]
    push_cast
    ring_nf
  have hu : χ (u * ((c:Word (2*p)) * ((x.val:ℤ) : Word (2*p)))) =
      turn ((u.val:ℝ)*(c*(x.val:ℝ))/2^(2*p)) := by
    simpa using χ_nat (2*p) (u.val*(c*x.val))
  rw [signal,tone,hu,he,← turn_add,← turn_add,← turn_pow,center]
  push_cast
  congr 1
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  field_simp
  ring

theorem axis_kernel (u : Word (2*p)) (c : ℕ) (b : ℤ) (v : ZMod M) :
    axis (signal M u c b) v = kernel M (center M u c b - v.val) := by
  rw [axis,ft,kernel]
  congr 1
  refine sum_bij' (fun x _ => x.val) (fun n _ => n)
    (fun x _ => mem_range.mpr (ZMod.val_lt x)) (fun _ _ => mem_univ _)
    (fun x _ => ZMod.natCast_zmod_val x) ?_ (fun x _ => term_eq u c b x v)
  exact fun n hn => (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (mem_range.mp hn))

omit [DecidableEq I] in
theorem kernel_product (u : Grid (2^(2*p)) I) (c : ℕ) (b : I → ℤ) (v : Grid M I) :
    law u c b v = ∏ i, ‖kernel M (center M (u i) c (b i) - (v i).val)‖^2 := by
  simp only [law,prob,axis_kernel]

theorem slice_formula (F : Grid (2^(2*p)) I → ℂ) (c : ℕ) (b : I → ℤ) (v : Grid M I) :
    coeff (slice F c b) v = ∑ u, coeff F u *
      ((∏ i, ‖kernel M (center M (u i) c (b i) - (v i).val)‖^2 : ℝ) : ℂ) := by
  simp only [slice_law,kernel_product]

end UnitaryQFT.Product.Transfer
