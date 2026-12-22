import UnitaryQFT.TCount.Certificate
import UnitaryQFT.TCount.Overlap

/-! Exact evaluation of the Fourier test. All integers multiply
sixteenth roots of unity. Only the final inequality uses bounds. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

namespace Four

theorem fourth_root : χ (4:Word 4) = Complex.I := by
  rw [χ_turn,turn,LinearQFT.phase,show (4:Word 4).val=4 by decide]
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast; ring

theorem fourth_sc : sc 4 = 1/4 := by
  have he : Real.sqrt ((2:ℝ)^4) = 4 := by
    rw [show (2:ℝ)^4 = 4^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [sc,he]; push_cast; ring

/-- Coefficient of χ(j) after moving each factor of i into the exponent. -/
def term (j x y : ℕ) : ℤ :=
  (if (x*y)%16 = j then sign x * (wRaw y).1 else 0) -
    (if (x*y+4)%16 = j then sign x * (wRaw y).2 else 0)

def freq (j : ℕ) := total (fun y => total (fun x => term j x y) 16) 16

def table : ℕ → ℤ
  | 0 => 64
  | 1 | 15 | 11 | 5 => 8
  | 2 | 14 => 48
  | 3 | 13 => 16
  | 6 | 10 => -48
  | 7 | 9 => -32
  | _ => 0

set_option maxHeartbeats 800000 in
theorem table_check : ∀ j : Fin 16, freq j.val = table j.val := by decide +kernel

theorem fourier_entry (x y : Word 4) :
    16 * (conj (w y) * (qft 4 y x * u x)).re =
      ∑ j : Word 4, (term j.val x.val y.val : ℝ) * (χ j).re := by
  have ha (j : Word 4) : (x.val*y.val)%16 = j.val ↔ x*y=j := by
    change x.val*y.val%(2^4) = j.val ↔ _
    rw [← ZMod.val_mul]; exact (ZMod.val_injective _).eq_iff
  have hb (j : Word 4) : (x.val*y.val+4)%16 = j.val ↔ x*y+4=j := by
    have he : x*y+4 = (↑(x.val*y.val+4 : ℕ) : Word 4) := by simp
    rw [he,← (ZMod.val_injective _).eq_iff (a:=(↑(x.val*y.val+4 : ℕ) : Word 4)) (b:=j),
      ZMod.val_natCast]; rfl
  simp only [term,ha,hb,Int.cast_sub,Int.cast_ite,Int.cast_zero,sub_mul,ite_mul,
    zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,if_true]
  rw [χ_add,fourth_root,qft_apply,fourth_sc]
  simp [u,w,vector,cpx,uRaw,Complex.mul_re,Complex.mul_im]
  ring

theorem evaluate : 16 * (star w ⬝ᵥ (qft 4 *ᵥ u)).re =
    ∑ j : Word 4, (table j.val : ℝ) * (χ j).re := by
  simp only [mulVec,dotProduct,Pi.star_apply,Complex.star_def,mul_sum,Complex.re_sum,
    fourier_entry]
  simp_rw [show ∀ y : Word 4,
      (∑ x : Word 4, ∑ j : Word 4, (term j.val x.val y.val : ℝ) * (χ j).re) =
        ∑ j : Word 4, ∑ x : Word 4, (term j.val x.val y.val : ℝ) * (χ j).re from
    fun _ => sum_comm]
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  have hx (y : Word 4) : ∑ x : Word 4, term j.val x.val y.val =
      total (fun x => term j.val x y.val) 16 := ws (fun x => term j.val x y.val)
  have h : ∑ y : Word 4, ∑ x : Word 4, term j.val x.val y.val = table j.val := by
    simp_rw [hx]
    exact (ws (fun y => total (fun x => term j.val x y) 16)).trans
      (table_check ⟨j.val,ZMod.val_lt j⟩)
  simp_rw [← sum_mul,← Int.cast_sum,h]

private theorem expand (f : Word 4 → ℝ) :
    ∑ j, f j = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15))))))))))))))) := by
  rw [← Equiv.sum_comp (ZMod.finEquiv (2^4)).toEquiv]
  change ∑ j : Fin 16, f ((ZMod.finEquiv 16) j) = _
  simp only [Fin.sum_univ_succ,Fintype.sum_empty,add_zero]
  rfl

theorem amplitude :
    (star w ⬝ᵥ (qft 4 *ᵥ u)).re =
      4 + 5 * Real.cos (Real.pi/8) + 6 * Real.sqrt 2 + Real.sin (Real.pi/8) := by
  have he := evaluate
  rw [expand] at he
  change _ = ((64:ℤ):ℝ) * (χ (0:Word 4)).re +
    (((8:ℤ):ℝ) * (χ (1:Word 4)).re +
    (((48:ℤ):ℝ) * (χ (2:Word 4)).re +
    (((16:ℤ):ℝ) * (χ (3:Word 4)).re +
    (((0:ℤ):ℝ) * (χ (4:Word 4)).re +
    (((8:ℤ):ℝ) * (χ (5:Word 4)).re +
    (((-48:ℤ):ℝ) * (χ (6:Word 4)).re +
    (((-32:ℤ):ℝ) * (χ (7:Word 4)).re +
    (((0:ℤ):ℝ) * (χ (8:Word 4)).re +
    (((-32:ℤ):ℝ) * (χ (9:Word 4)).re +
    (((-48:ℤ):ℝ) * (χ (10:Word 4)).re +
    (((8:ℤ):ℝ) * (χ (11:Word 4)).re +
    (((0:ℤ):ℝ) * (χ (12:Word 4)).re +
    (((16:ℤ):ℝ) * (χ (13:Word 4)).re +
    (((48:ℤ):ℝ) * (χ (14:Word 4)).re +
    (((8:ℤ):ℝ) * (χ (15:Word 4)).re))))))))))))))) at he
  have h8 : χ (8:Word 4) = -1 := by
    rw [show (8:Word 4) = 4+4 by decide,χ_add,fourth_root,Complex.I_mul_I]
  have h5 : (χ (5:Word 4)).re = -(χ (3:Word 4)).re := by
    rw [show (5:Word 4) = 8 + (-3) by decide,χ_add,h8,χ_neg]; simp
  have h6 : (χ (6:Word 4)).re = -(χ (2:Word 4)).re := by
    rw [show (6:Word 4) = 8 + (-2) by decide,χ_add,h8,χ_neg]; simp
  have h7 : (χ (7:Word 4)).re = -(χ (1:Word 4)).re := by
    rw [show (7:Word 4) = 8 + (-1) by decide,χ_add,h8,χ_neg]; simp
  have h9 : (χ (9:Word 4)).re = -(χ (1:Word 4)).re := by
    rw [show (9:Word 4) = 8 + 1 by decide,χ_add,h8]; simp
  have h10 : (χ (10:Word 4)).re = -(χ (2:Word 4)).re := by
    rw [show (10:Word 4) = 8 + 2 by decide,χ_add,h8]; simp
  have h11 : (χ (11:Word 4)).re = -(χ (3:Word 4)).re := by
    rw [show (11:Word 4) = 8 + 3 by decide,χ_add,h8]; simp
  have h13 : (χ (13:Word 4)).re = (χ (3:Word 4)).re := by
    rw [show (13:Word 4) = -3 by decide,χ_neg]; simp
  have h14 : (χ (14:Word 4)).re = (χ (2:Word 4)).re := by
    rw [show (14:Word 4) = -2 by decide,χ_neg]; simp
  have h15 : (χ (15:Word 4)).re = (χ (1:Word 4)).re := by
    rw [show (15:Word 4) = -1 by decide,χ_neg]; simp
  have hz : χ (1:Word 4) = (Real.cos (Real.pi/8) : ℂ) +
      (Real.sin (Real.pi/8) : ℂ) * Complex.I := by
    rw [χ_turn,turn,LinearQFT.phase,show (1:Word 4).val=1 by decide,
      show 2*Real.pi*(↑(1:ℕ)/(2:ℝ)^4)=Real.pi/8 by push_cast; ring,
      Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
  have h3 : (χ (3:Word 4)).re = Real.sin (Real.pi/8) := by
    rw [show (3:Word 4) = 4 + -1 by decide,χ_add,fourth_root,χ_neg,hz]
    generalize Real.sin (Real.pi/8) = s; generalize Real.cos (Real.pi/8) = c; simp
  have h2 : (χ (2:Word 4)).re = Real.sqrt 2/2 := by
    rw [χ_turn,turn,LinearQFT.phase,show (2:Word 4).val=2 by decide,
      show 2*Real.pi*(↑(2:ℕ)/(2:ℝ)^4)=Real.pi/4 by push_cast; ring,
      Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos, Real.cos_pi_div_four]
    simp
  rw [h5,h6,h7,h9,h10,h11,h13,h14,h15,h2,h3,hz,χ_zero] at he
  norm_num at he
  rw [Real.cos_pi_div_eight,Real.sin_pi_div_eight]
  linarith

theorem ideal : 611 / 2 < hits w (qft 4 *ᵥ u) := by
  have ht := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have ht' := Real.sqrt_nonneg 2
  have hl : (1414:ℝ)/1000 < Real.sqrt 2 := by nlinarith
  have hu : Real.sqrt 2 < (1415:ℝ)/1000 := by nlinarith
  have hc : (923:ℝ)/1000 < Real.cos (Real.pi/8) := by
    rw [Real.cos_pi_div_eight]
    nlinarith [Real.sq_sqrt (show 0 ≤ 2 + Real.sqrt 2 by positivity),
      Real.sqrt_nonneg (2 + Real.sqrt 2)]
  have hs : (382:ℝ)/1000 < Real.sin (Real.pi/8) := by
    rw [Real.sin_pi_div_eight]
    nlinarith [Real.sq_sqrt (show 0 ≤ 2 - Real.sqrt 2 by linarith),
      Real.sqrt_nonneg (2 - Real.sqrt 2)]
  have hh : (17481:ℝ)/1000 < ‖star w ⬝ᵥ (qft 4 *ᵥ u)‖ :=
    lt_of_lt_of_le (by rw [amplitude]; linarith) (Complex.re_le_norm _)
  unfold hits
  nlinarith

end Four
