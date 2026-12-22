import UnitaryQFT.Strips.Cubic

/-! Summing the weighted norms over all terms of a single corrected row increases the bound of one by at most 16P⁻²⁸. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Strips

open Calibration Exact
open scoped Real
variable {x y m n p k j h s b d t r a l : ℕ}

open Digits
noncomputable section

open scoped Classical

def normSum (p k h b d n : ℕ) :=
  ∑ u : Entry p k, ‖effect h b d n u‖*rate^amount b u

def billSum (p k h b d n : ℕ) :=
  ∑ u : Row p k, ‖part h b d n u‖*rate^length b u

theorem cube_total (f : Factor p k → ℝ) :
    ∑ u : Triple p k, f u.1*f u.2.1*f u.2.2 = (∑ i, f i)^3 := by
  simp only [Fintype.sum_prod_type,←mul_sum,←sum_mul]
  ring

theorem cube_norm (p k h b d n : ℕ) :
    (∑ u : Triple p k, ‖cubicTerm h b d n u‖*rate^three b u) =
      (‖center p k h b d n‖+normSum p k h b d n)^3 := by
  let f := fun u : Factor p k => ‖localTerm h b d n u‖*rate^bill b u
  have he : ∑ u, f u = ‖center p k h b d n‖+normSum p k h b d n := by
    rw [Fintype.sum_option];simp [f,localTerm,bill,normSum]
  rw [←he,←cube_total]
  refine sum_congr rfl fun u _ => ?_
  simp only [cubicTerm,three,pow_add,norm_mul,RCLike.norm_conj,f]
  ring

set_option maxHeartbeats 600000 in
theorem bill_eq (p k h b d n : ℕ) :
    billSum p k h b d n =
      ‖quick p k h b d n‖ +
      (3*normSum p k h b d n +
        ((‖center p k h b d n‖+normSum p k h b d n)^3-‖center p k h b d n‖^3))/2 := by
  have h₁ (u : Entry p k) :
      ‖part h b d n (some (.inl u))‖*rate^length b (some (.inl u)) =
        3*(‖effect h b d n u‖*rate^amount b u)/2 := by
    simp only [part,length,norm_div,norm_mul,Complex.norm_ofNat];ring
  have h₂ (u : Triple p k) :
      ‖part h b d n (some (.inr u))‖*rate^length b (some (.inr u)) =
        (if u = emptyRow then 0 else ‖cubicTerm h b d n u‖*rate^three b u)/2 := by
    simp only [part,length]
    split <;> simp [mul_div_right_comm]
  rw [billSum,Fintype.sum_option,Fintype.sum_sum_type]
  simp only [h₁,h₂,←sum_div,←mul_sum]
  rw [exclude (fun u : Triple p k => ‖cubicTerm h b d n u‖*rate^three b u) emptyRow,
    cube_norm]
  simp only [part,length,pow_zero,mul_one,cubicTerm,emptyRow,three,bill,localTerm,add_zero,
    norm_mul,RCLike.norm_conj,normSum]
  ring

theorem algebra {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 2) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (3*v+((u+v)^3-u^3))/2 ≤ 16*v := by
  have hh : (u+v)^2+(u+v)*u+u^2 ≤ 29 := by
    nlinarith [mul_self_le_mul_self hu hu', mul_self_le_mul_self hv hv', mul_le_mul hu' hv' hv (by norm_num)]
  linarith [mul_le_mul_of_nonneg_right hh hv]

variable (q : Ready p k h b d)
include q

theorem row_norm (hn : n ≤ 2^k) : billSum p k h b d n ≤ 1+16/(2:ℝ)^(28*p) := by
  have ha : ‖center p k h b d n‖ ≤ 2 := limited hn ((short_bound q).trans (by norm_num)) _
  have hx : normSum p k h b d n ≤ 1/(2:ℝ)^(28*p) := weighted q hn
  have hy : normSum p k h b d n ≤ 1 :=
    hx.trans (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  have hz : 0 ≤ normSum p k h b d n :=
    sum_nonneg fun _ _ => by unfold rate; positivity
  rw [bill_eq]
  exact add_le_add (quick_norm q hn)
    ((algebra (norm_nonneg _) ha hz hy).trans
      ((mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring)))

end

end Strips

end UnitaryQFT.Preprocessing.Wired
