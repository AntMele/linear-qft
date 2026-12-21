import UnitaryQFT.Product.ResidualEnergy
import UnitaryQFT.Product.MaskPlane

/-! Translating either of the two inner masks only changes phases
and possibly negates the Fourier label. We use a quarter of the
activity budget twice and a half for the last factor. -/
noncomputable section
namespace UnitaryQFT.Product.Residual
open Finset
open scoped ComplexConjugate
variable {M : ℕ} [NeZero M] {I : Type} [Fintype I] [DecidableEq I]
  {J : Type} [Fintype J]

local notation "G" => Grid M I

theorem translated (f : G → ℂ) (z u : G) :
    ‖coeff (fun x => f (z-x)) u‖ = ‖coeff f (-u)‖ := by
  have he : coeff (fun x => f (z-x)) u = coeff f (-u) * wave u (-z) := by
    conv => rhs; lhs; unfold coeff
    rw [coeff,div_mul_eq_mul_div,sum_mul]
    congr 1
    refine Fintype.sum_equiv (Equiv.subLeft z) _ _ ?_
    intro x
    change f (z-x) * wave u (-x) = f (z-x) * wave (-u) (-(z-x)) * wave u (-z)
    rw [show wave (-u) (-(z-x)) = wave u (z-x) by simp [wave,sub_eq_add_neg,add_comm],
      mul_assoc,← wave_add,show z-x + -z = -x by abel]
  rw [he,norm_mul,wave_norm,mul_one]

theorem translated_conj (f : G → ℂ) (z u : G) :
    ‖coeff (fun x => conj (f (z-x))) u‖ = ‖coeff f u‖ := by
  have hn := translated f z (-u)
  rw [neg_neg] at hn
  rw [← hn,← RCLike.norm_conj (coeff (fun x => f (z-x)) (-u))]
  simp only [coeff,map_div₀,map_sum,map_mul,map_natCast,conjugate,neg_neg]
  simp [wave]

open Mask
variable {m : ℕ}

omit [DecidableEq I] in
theorem difference {u v : Grid (2^m) I} {t r : ℝ}
    (hu : u ∈ sparse m I (t/2) (r/2)) (hv : v ∈ sparse m I (t/2) (r/2)) :
    u-v ∈ sparse m I t r := by
  simp only [sparse,mem_filter,mem_univ,true_and] at *
  have he := Nat.cast_le (α:=ℝ) |>.mpr (weight_sub u v t)
  rw [Nat.cast_add] at he
  linarith

theorem submask (f : Grid (2^m) I → ℂ) (z : Grid (2^m) I) (t r : ℝ) :
    tail (sparse m I t r) (fun x => f (z-x)) = tail (sparse m I t r) f := by
  unfold tail
  simp only [translated]
  refine sum_nbij' (fun u => -u) (fun u => -u) ?_ ?_ ?_ ?_ ?_ <;>
    simp [sparse,weight_neg]

theorem combine {f b c : Grid (2^m) I → ℂ} (z : Grid (2^m) I)
    (hf : ∑ u, ‖coeff f u‖^2 ≤ 1) (hb : ∑ u, ‖coeff b u‖ ≤ 1)
    (hc : ∑ u, ‖coeff c u‖ ≤ 1) (t r : ℝ) :
    energy (sparse m I t r) (fun x => f x * b (z-x) * conj (c (z-x))) ≤
      energy (sparse m I (t/2/2) (r/2/2)) f +
      tail (sparse m I (t/2/2) (r/2/2)) b + tail (sparse m I (t/2) (r/2)) c := by
  let g := fun x => conj (b (z-x))
  let h := fun x => c (z-x)
  have hg : ∑ u, ‖coeff g u‖ ≤ 1 := by simpa only [g,translated_conj] using hb
  have hh : ∑ u, ‖coeff h u‖ ≤ 1 := by
    simp only [h,translated]
    exact (Equiv.sum_comp (Equiv.neg _) (fun u => ‖coeff c u‖)).le.trans hc
  have he := energy_product (S:=sparse m I (t/2) (r/2)) (T:=sparse m I (t/2) (r/2))
    (V:=sparse m I t r) (fun _ hu _ hv => difference hu hv) (energy_total hf hg) hh
  have hd := energy_product (S:=sparse m I (t/2/2) (r/2/2)) (T:=sparse m I (t/2/2) (r/2/2))
    (V:=sparse m I (t/2) (r/2)) (fun _ hu _ hv => difference hu hv) hf hg
  have ht := he.trans (add_le_add_right hd _)
  rw [show tail (sparse m I (t/2) (r/2)) h = _ from submask c z _ _] at ht
  simpa only [g,h,starRingEnd_self_apply,tail,translated_conj] using ht

end UnitaryQFT.Product.Residual
