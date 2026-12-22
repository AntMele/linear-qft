import UnitaryQFT.TCount.Contraction
import UnitaryQFT.Precision.Norm

/-! The integer-norm test of Appendix N, allowing the two embeddings
to have different, non-unit normalizations. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

open Precision (t t_sq t_pos D D' D_pos D'_pos D_norm Scaled)

private def Lattice (x y : ℝ) : Prop :=
  ∃ a b : ℤ, x = a + b*t ∧ y = a - b*t

namespace Lattice
variable {x x' y y' : ℝ}

private theorem sub (h : Lattice x x') (g : Lattice y y') :
    Lattice (x-y) (x'-y') := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl⟩ := g
  exact ⟨a-c,b-d,by push_cast; ring,by push_cast; ring⟩

private theorem mul (h : Lattice x x') (g : Lattice y y') :
    Lattice (x*y) (x'*y') := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl⟩ := g
  refine ⟨a*c+2*b*d,a*d+b*c,?_,?_⟩ <;> push_cast <;>
    linear_combination (b:ℝ)*d*t_sq

private theorem square (h : Lattice x x') : Lattice (x^2) (x'^2) := by
  rw [sq,sq]; exact h.mul h

private theorem integral (h : Lattice x x') : ∃ z : ℤ, x*x' = (z:ℝ) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  refine ⟨a^2-2*b^2,?_⟩
  push_cast; linear_combination -(b:ℝ)^2*t_sq

private theorem zero_left (h : Lattice x x') (he : x=0) : x'=0 := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  by_cases hb : b = 0
  · simpa [hb] using he
  exfalso
  apply irrational_sqrt_two.ne_rational (-a) b
  rw [eq_div_iff (by exact_mod_cast hb : (b:ℝ) ≠ 0),Int.cast_neg]
  change t*_ = _; linarith

private theorem swap (h : Lattice x x') : Lattice x' x := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  exact ⟨a,-b,by push_cast; ring,by push_cast; ring⟩

private theorem gap (hp : Lattice x x') (ha : Lattice y y') (hx : x ≠ 0)
    (hy : y^2 ≤ D*x^2) (hy' : y'^2 ≤ D'*x'^2) :
    1 ≤ (D*x^2-y^2)*(D'*x'^2-y'^2) := by
  have hd : Lattice D D' := ⟨4,-2,by norm_num [D]; ring,by norm_num [D']⟩
  have hg := (hd.mul hp.square).sub ha.square
  obtain ⟨z,hz⟩ := hg.integral
  have hn : D*x^2-y^2 ≠ 0 := by
    intro he
    have he' := hg.zero_left he
    obtain ⟨u,hu⟩ := hp.integral
    obtain ⟨v,hv⟩ := ha.integral
    have hu0 : (u:ℝ) ≠ 0 := by
      rw [← hu]; exact mul_ne_zero hx (mt hp.swap.zero_left hx)
    have hsq : (v:ℝ)^2 = 8*(u:ℝ)^2 := by
      rw [← hu,← hv,mul_pow,← sub_eq_zero.mp he,← sub_eq_zero.mp he',mul_pow,← D_norm]
      ring
    apply irrational_sqrt_two.ne_rational |v| (2*|u|)
    rw [Int.cast_mul,Int.cast_ofNat,Int.cast_abs,Int.cast_abs,
      eq_div_iff (by positivity : 2*|(u:ℝ)| ≠ 0)]
    change t*_ = _
    apply (sq_eq_sq₀ (by have := t_pos; positivity) (abs_nonneg _)).mp
    rw [mul_pow,t_sq,mul_pow,sq_abs,sq_abs,hsq]; ring
  have hz0 : 0 < (z:ℝ) := by
    rw [← hz]
    exact mul_pos (lt_of_le_of_ne (sub_nonneg.mpr hy) hn.symm)
      (lt_of_le_of_ne (sub_nonneg.mpr hy') (Ne.symm (mt hg.swap.zero_left hn)))
  rw [hz]
  exact_mod_cast Int.add_one_le_of_lt (by exact_mod_cast hz0 : 0 < z)

end Lattice

theorem precision_gap {p p' a a' q : ℝ} {k : ℕ}
    (hp : Scaled k (p:ℂ) (p':ℂ)) (ha : Scaled k (a:ℂ) (a':ℂ))
    (hpos : 0 < p) (hmax : p ≤ 2^k) (hpos' : 0 ≤ p') (hmax' : p' ≤ 2^k)
    (hb : a^2 ≤ D*p^2) (hb' : a'^2 ≤ D'*p'^2)
    (hq : 0 ≤ q) (htest : D*p^2-a^2 ≤ 4*D*p^2*q) :
    1 ≤ 32 * (2:ℝ)^(6*k) * q := by
  have sp : Lattice (t^k*p) ((-t)^k*p') := hp.real
  have sa : Lattice (t^k*a) ((-t)^k*a') := ha.real
  have hg := sp.gap sa (by have := t_pos; positivity)
    (by rw [mul_pow,mul_pow,mul_left_comm D]; gcongr)
    (by rw [mul_pow,mul_pow,mul_left_comm D']; gcongr)
  have he : 1 ≤ (4:ℝ)^k * ((D*p^2-a^2)*(D'*p'^2-a'^2)) := by
    have hh : (t^k)^2 = (2:ℝ)^k := by rw [← pow_mul,Nat.mul_comm,pow_mul,t_sq]
    have hh' : ((-t)^k)^2 = (2:ℝ)^k := by rw [← pow_mul,Nat.mul_comm,pow_mul,neg_sq,t_sq]
    simp only [mul_pow,hh,hh'] at hg
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,Nat.mul_comm,pow_mul]
    convert hg using 1; ring
  have hd := D_pos
  have hd' := D'_pos
  calc
    _ ≤ _ := he
    _ ≤ 4^k * ((4*D*((2:ℝ)^k)^2*q)*(D'*((2:ℝ)^k)^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul (htest.trans (by gcongr)) _ (sub_nonneg.mpr hb') (by positivity)
      exact (sub_le_self _ (sq_nonneg _)).trans (by gcongr)
    _ = _ := by
      rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,Nat.mul_comm,pow_mul,
        Nat.mul_comm 6 k,pow_mul]
      linear_combination 4*((2:ℝ)^k)^6*q*D_norm
