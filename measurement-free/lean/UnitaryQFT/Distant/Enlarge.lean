import UnitaryQFT.Distant.Far

/-! We enlarge only the distinguished group. The resulting family still satisfies the same smallness condition as in the original error estimate. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Distant

open Probes BitPairs Aligned Multiplicity Grouped
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}


noncomputable section

def base (p : ℕ) (X Y : Streams) := arguments p (Dyadic.wordWidth p) X Y
def larger (p : ℕ) (X Y : Streams) (j : Grp p) :=
  (if j = special p then (2:ℂ)^liftAt p else 1) * base p X Y j

theorem special_value (p : ℕ) (X Y : Streams) :
    family p (Dyadic.wordWidth p) X Y (special p) = longSum p (Dyadic.wordWidth p) X Y := by
  rw [special,family,BitPairs.extend,Equiv.symm_apply_apply,Sum.elim_inr,if_pos rfl]

theorem small (hp : 2 ≤ p) (X Y : Streams) : Small p (larger p X Y) := by
  intro j
  rw [larger,base,arguments]
  split
  · next hj =>
    rw [hj,special_value,norm_mul,norm_mul,Complex.norm_ofNat,norm_pow,Complex.norm_ofNat,
      mul_left_comm ((2:ℝ)^liftAt p)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (far_sum hp X Y)
      (by norm_num : (0:ℝ) ≤ 8)) (by positivity : 0 ≤ (2:ℝ)^(64*p))).trans ?_
    have hb : (2:ℝ)^(64*p + (3+labelCost p) + (28*p)) ≤ 2^(128*p) :=
      pow_le_pow_right₀ (by norm_num) (by unfold labelCost;omega)
    simp only [pow_add] at hb
    norm_num at hb
    rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact hb
  · rw [one_mul,norm_mul,Complex.norm_ofNat]
    exact BitPairs.budget hp X Y j

theorem enlarge (X Y : Streams) (x : Counts p) :
    ‖weight (larger p X Y) x‖ =
    (2:ℝ)^(liftAt p * far x) * ‖weight (base p X Y) x‖ := by
  simp only [weight,larger,mul_pow,prod_mul_distrib,norm_mul,norm_prod,ite_pow,one_pow]
  congr 1
  rw [prod_eq_single (special p)]
  · simp [far,norm_pow,pow_mul]
  · intro j _ hj
    simp [hj]
  · simp

theorem weight_vanish (X Y : Streams) {x : Counts p} (h : ¬padded x) :
    weight (base p X Y) x = 0 := by
  simp only [base,arguments,weight,mul_pow,prod_mul_distrib,family]
  rw [show (∏ i, BitPairs.extend (shortSum p (Dyadic.wordWidth p) X Y)
    (longSum p (Dyadic.wordWidth p) X Y) 0 i ^ values x i) = 0 from ignore h _ _,mul_zero]

theorem base_weight (X Y : Streams) {x : Counts p} (h : padded x) :
    weight (base p X Y) x = 8^degree x *
      (weight (shortSum p (Dyadic.wordWidth p) X Y) (locals x) *
        longSum p (Dyadic.wordWidth p) X Y ^ far x) := by
  simp only [base,arguments,weight,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,degree,family]
  exact congrArg ((8:ℂ) ^ degree x * ·) (main_product h _ _)

end

end Distant

end UnitaryQFT.Preprocessing.Wired
