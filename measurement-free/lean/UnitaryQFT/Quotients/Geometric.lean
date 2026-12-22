import UnitaryQFT.Quotients.Thresholds

/-! The quotient supplies the first factor of the geometric sum. Even one half is a sufficient upper bound on the ratio for the required precision. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Quotients

variable {g p l k m n d s r a b i j K H q w J : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}
open Select


open Sampling

def limit (p : ℕ) := 2^(p+5)

theorem identity (hj : j < 2^p) :
    approx (entry p j) = (1 - (ratioB (entry p j)) ^ limit p)/((j+1:ℕ):ℂ) := by
  let z := ratioB (entry p j)
  have he : (((j+1:ℕ):ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  apply (eq_div_iff he).2
  rw [mul_comm,Nat.cast_add,Nat.cast_one,approx,←mul_assoc,balance hj]
  change (1-z) * (∑ i ∈ range (limit p), z^i) = 1 - z^limit p
  rw [mul_comm,←neg_sub z 1,mul_neg,geom_sum_mul,neg_sub]

theorem error (hp : 1 ≤ p) (hj : j < 2^p) :
    ‖approx (entry p j) - 1/((j+1:ℕ):ℂ)‖ ≤ 1/2^limit p := by
  rw [identity hj,←sub_div,sub_right_comm,sub_self,zero_sub,norm_div,norm_neg,
    norm_pow,Complex.norm_natCast]
  refine (div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos j : (1:ℝ) ≤ ↑(j+1))).trans ?_
  simpa [div_pow] using pow_le_pow_left₀ (norm_nonneg _) (ratio_le hp (entry p j)) (limit p)

noncomputable def piece (z : Entry p) (t : Word (p+5)) :=
  portion z.1 * (portion z.2)^t.val / 2^(3*p*t.val)

theorem piece_eq (z : Entry p) (t : Word (p+5)) :
    piece z t = portion z.1 * (ratioB z)^t.val := by
  rw [piece,ratioB,div_pow,pow_mul,mul_div_assoc]

theorem average_piece (z : Entry p) : avg (piece z) = approx z / 2^(p+5) := by
  rw [avg_words]
  simp only [piece_eq,←mul_sum,Series.Parts.word_sum (fun i => (ratioB z)^i)]
  rfl

end Quotients

end UnitaryQFT.Preprocessing.Wired
