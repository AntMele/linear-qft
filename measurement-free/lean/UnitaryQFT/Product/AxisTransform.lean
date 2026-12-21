import UnitaryQFT.Product.FourierSample

/-! Second Fourier transform for cyclic translations of the base
vertices. We allow any fixed enumeration of the vertices. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Sample
open Finset Complex
open scoped ComplexConjugate
variable {n : ℕ} [NeZero n] {X : Type} [Fintype X]

theorem conj_char (z : ZMod n) : conj (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  have hu : ‖ZMod.stdAddChar z‖ = 1 := by simp [ZMod.stdAddChar_apply]
  apply mul_left_cancel₀ (show ZMod.stdAddChar z ≠ 0 from norm_ne_zero_iff.mp
    (by rw [hu]; norm_num))
  rw [← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,hu]
  norm_num

theorem char_sum (t : ZMod n) :
    ∑ i, ZMod.stdAddChar (t*i) = if t=0 then (n:ℂ) else 0 := by
  split_ifs with h
  · simp [h,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)

def ft (e : X ≃ ZMod n) (x : X → ℂ) (k : ZMod n) :=
  ∑ j, ZMod.stdAddChar (e j*k)*x j

theorem parseval (e : X ≃ ZMod n) (x : X → ℂ) :
    ∑ k, ‖ft e x k‖^2 = (n:ℝ)*∑ j, ‖x j‖^2 := by
  classical
  have hs (j l : X) :
      ∑ k : ZMod n, ZMod.stdAddChar (e j*k) * x j *
        (ZMod.stdAddChar (-(e l*k)) * conj (x l)) =
        if j = l then (n:ℂ)*(conj (x j)*x j) else 0 := by
    have h (k : ZMod n) : ZMod.stdAddChar (e j*k) * x j *
        (ZMod.stdAddChar (-(e l*k)) * conj (x l)) =
        ZMod.stdAddChar ((e j-e l)*k) * (x j*conj (x l)) := by
      rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul]
      ring
    simp_rw [h]
    rw [← sum_mul,char_sum]
    simp only [sub_eq_zero,e.injective.eq_iff]
    split_ifs with he
    · subst l; ring
    · simp
  apply Complex.ofReal_injective
  simp only [ofReal_sum,ofReal_mul,ofReal_natCast,← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self]
  simp only [ft,map_sum,map_mul,conj_char,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  have ht (i : X) (k : ZMod n) := mul_comm (ZMod.stdAddChar (-(e i*k)) * conj (x i))
    (ZMod.stdAddChar (e j*k) * x j)
  simp_rw [ht,hs]
  simp

def move (e : X ≃ ZMod n) (s : ZMod n) : Equiv.Perm X :=
  (e.trans (Equiv.addRight s)).trans e.symm

theorem ft_shift (e : X ≃ ZMod n) (x : X → ℂ) (s k : ZMod n) :
    ft e (x ∘ move e s) k = ZMod.stdAddChar (-(s*k))*ft e x k := by
  rw [ft,ft,Finset.mul_sum]
  refine Fintype.sum_equiv (move e s) _ _ fun u => ?_
  simp only [Function.comp_apply,← mul_assoc,← AddChar.map_add_eq_mul,move,
    Equiv.trans_apply,Equiv.coe_addRight,Equiv.apply_symm_apply,add_mul]
  ring_nf

end UnitaryQFT.Product.Cyclic.Sample
