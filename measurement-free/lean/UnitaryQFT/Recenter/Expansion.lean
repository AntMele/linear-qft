import UnitaryQFT.Recenter.Rows

/-! The row after n steps evaluates to the corresponding degree
n-1 polynomial at z+x. In particular we need only one table for
all choices of x in the inverse correction. -/
namespace UnitaryQFT.Preprocessing.Calibration.Recenter
open LinearQFT Exact Finset
open Exact.Run

variable {s n d m k p v : ℕ}

noncomputable section

def value (u : ℕ → ℂ) (n : ℕ) (x : ℂ) := ∑ j ∈ range n, u j * x^j

theorem step (a : Poly s) (z : Gaussian) (k d i n : ℕ) (x : ℂ) :
    value (coeff a z k d i (n+1)) (n+1) x =
      value (coeff a z k d (i+1) n) n x * (z.val k + x) + a i / (2:ℂ)^d := by
  let c := coeff a z k d (i+1) n
  have he : c 0 + ∑ j ∈ range n, c (j+1) * x^(j+1) = value c n x := by
    have hh : value c (n+1) x = value c n x := by
      unfold value
      rw [sum_range_succ,show c n = 0 from tail _ _ _ _ _ _ _ le_rfl, zero_mul,add_zero]
    conv => rhs; rw [← hh]
    rw [value,sum_range_succ',pow_zero,mul_one,add_comm]
  unfold value
  rw [sum_range_succ',constant,pow_zero,mul_one]
  simp only [next,add_mul,sum_add_distrib]
  have h₁ : ∑ j ∈ range n, c (j+1)*z.val k*x^(j+1) =
      (∑ j ∈ range n, c (j+1)*x^(j+1))*z.val k := by
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by ring
  have h₂ : ∑ j ∈ range n, c j*x^(j+1) = value c n x * x := by
    simp only [value,sum_mul,pow_succ,mul_assoc]
  change ((∑ j ∈ range n, c (j+1)*z.val k*x^(j+1)) + ∑ j ∈ range n, c j*x^(j+1)) +
    (c 0*z.val k + a i / (2:ℂ)^d) = value c n x * (z.val k+x) + _
  rw [h₁,h₂,← he]
  ring

theorem expand (a : Poly s) (z : Gaussian) (k d i n : ℕ) (x : ℂ) :
    value (coeff a z k d i n) n x =
      (∑ j ∈ range n, (a (i+j:ℕ) : ℂ) * (z.val k+x)^j) / 2^d := by
  induction n generalizing i with
  | zero => simp [value]
  | succ n ih =>
    rw [step,ih,sum_range_succ',pow_zero,mul_one,Nat.add_zero,div_mul_eq_mul_div,←add_div]
    simp only [← Nat.add_assoc,Nat.add_right_comm i _ 1,Nat.add_zero,pow_succ,sum_mul,mul_assoc]

theorem center (a : Poly s) (z : Gaussian) (k d : ℕ) (x : ℂ) :
    value (coeff a z k d 0 (2^s)) (2^s) x = polyAt a d (z.val k+x) := by
  rw [expand,polyAt,←sum_words]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.zero_add,ZMod.val_natCast_of_lt (mem_range.mp hj)]

def defect (u : ℕ → ℂ) (j : ℕ) := (if j = 0 then 1 else 0) - u j

theorem defect_value (u : ℕ → ℂ) (x : ℂ) (hn : 0 < n) :
    value (defect u) n x = 1 - value u n x := by
  simp only [value,defect,sub_mul,sum_sub_distrib,ite_mul,zero_mul,one_mul]
  simp [hn]

theorem centered (a : Poly s) (z : Gaussian) (k d : ℕ) :
    1 - eval a d =
      value (defect (coeff a z k d 0 (2^s))) (2^s) (χ (1:Word s) - z.val k) := by
  rw [defect_value _ _ (by positivity),center,add_sub_cancel,polyAt,eval]
  simp only [character_pow]

end
end UnitaryQFT.Preprocessing.Calibration.Recenter
