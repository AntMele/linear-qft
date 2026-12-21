import UnitaryQFT.Product.MaskFourier
import UnitaryQFT.Product.Active

/-! Appendix G. Active bits of ordinary integer Fourier labels on
dyadic words. Bit j below has place value 2^j. The corresponding
step of the conditional sampling law has index m−1−j. -/
noncomputable section
namespace UnitaryQFT.Product.Mask
open LinearQFT Finset Subword
open scoped Real Classical ComplexConjugate

variable {m : ℕ} {I : Type} [Fintype I] {t : ℝ}

def near (x : Word m) := (Cyclic.mag x : ℝ) / 2^m

theorem near_nonneg (x : Word m) : 0 ≤ near x := by unfold near; positivity

theorem near_bounds (x : Word m) :
    near x ≤ (x.val : ℝ) / 2^m ∧ near x ≤ 1 - (x.val : ℝ) / 2^m := by
  have hn : Cyclic.mag x ≤ x.val ∧ Cyclic.mag x + x.val ≤ 2^m := by
    have := ZMod.val_lt x
    rw [Cyclic.mag,ZMod.valMinAbs_def_pos]
    split <;> omega
  unfold near
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast hn.1) (by positivity),?_⟩
  rw [le_sub_iff_add_le,← add_div,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast hn.2

theorem heat_lower (x : Word m) (j : Fin m) :
    4 * (near (2^j.val * x))^2 ≤ heat (j.rev.val+1) x.val := by
  let z := 2^j.val * x
  have h := chord_lower ((z.val:ℝ) / 2^m) (near z) (near_nonneg z)
    (near_bounds z).1 (near_bounds z).2
  have hc : turn (-((z.val:ℝ)/2^m)) = phase (-(2 * theta (j.rev.val+1) x.val)) := by
    rw [turn,mul_neg,phase_neg,phase_neg,← full_phase,fullPhase,Fin.rev_rev,mul_comm x,χ_turn]
    rfl
  rw [hc] at h
  have hs := pow_le_pow_left₀ (mul_nonneg (by norm_num) (near_nonneg z)) h 2
  rw [phase_sub_sq,Real.cos_neg,Real.cos_two_mul'] at hs
  change 4*(near z)^2 ≤ Real.sin (theta (j.rev.val+1) x.val)^2
  linarith [Real.sin_sq_add_cos_sq (theta (j.rev.val+1) x.val)]

def active (t : ℝ) (x : Grid (2^m) I) :=
  univ.filter (fun ij : I × Fin m => t ≤ near (2^ij.2.val * x ij.1))

def weight (t : ℝ) (x : Grid (2^m) I) := (active t x).card

theorem weight_le (ht : 0 ≤ t) (x : Grid (2^m) I) :
    (weight t x : ℝ) * (4*t^2) ≤ intensity x := by
  let F (z : I × Fin m) := heat (z.2.rev.val+1) (x z.1).val
  calc
    _ = ∑ _ ∈ active t x, 4*t^2 := by rw [sum_const,nsmul_eq_mul,weight]
    _ ≤ ∑ z ∈ active t x, F z := by
      refine sum_le_sum fun z hz => ?_
      apply le_trans _ (heat_lower (x z.1) z.2)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht (mem_filter.mp hz).2 2) (by norm_num)
    _ ≤ ∑ z, F z := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun z _ _ => sq_nonneg _)
    _ = _ := by
      rw [Fintype.sum_prod_type,intensity]
      refine sum_congr rfl fun i _ => ?_
      rw [accumulated,← Fin.sum_univ_eq_sum_range (fun j => heat (j+1) (x i).val)]
      exact Equiv.sum_comp Fin.revPerm (fun j : Fin m => heat (j.val+1) (x i).val)

theorem weight_add (x y : Grid (2^m) I) (t : ℝ) :
    weight t (x+y) ≤ weight (t/2) x + weight (t/2) y := by
  have he : active t (x+y) ⊆ active (t/2) x ∪ active (t/2) y := by
    rintro ⟨i,j⟩ h
    simp only [active,mem_filter,mem_univ,true_and,Pi.add_apply,mem_union,mul_add] at h ⊢
    have hs (z w : Word m) : near (z+w) ≤ near z + near w := by
      unfold near
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Cyclic.mag_add z w) (by positivity)
    by_contra! hne
    linarith [hs (2^j.val * x i) (2^j.val * y i)]
  exact (card_le_card he).trans (card_union_le _ _)

theorem weight_neg (x : Grid (2^m) I) (t : ℝ) : weight t (-x) = weight t x := by
  simp [weight,active,near]

theorem weight_sub (x y : Grid (2^m) I) (t : ℝ) :
    weight t (x-y) ≤ weight (t/2) x + weight (t/2) y := by
  rw [sub_eq_add_neg,← weight_neg y]
  exact weight_add _ _ _

end UnitaryQFT.Product.Mask
