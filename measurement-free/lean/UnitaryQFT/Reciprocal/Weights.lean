import UnitaryQFT.Reciprocal.Atoms

/-! Fix the degrees. Summing over all choices of digits gives the product of those coefficients times the required power of the argument. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Reciprocal

open Digits Inverse Calibration Recenter
open scoped Classical
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}

def places (u : Positions n p) := ∑ i, ((u i).2.val+1)
def turns (u : Positions n p) := ∑ i, exponent (u i).1

def matchesAll (t : Digits.Data) (s : ℕ) (j : Choices k p) (u : Positions n p) :=
  ∀ i, target t s (arg j i.val (u i)) = true

noncomputable def piece (t : Digits.Data) (s : ℕ) (j : Choices k p) (u : Positions n p) : ℂ :=
  ∏ i : Fin n, atom t s j i.val (u i)

theorem weight (j : Choices k p) (u : Positions n p) :
    piece t s j u = if matchesAll t s j u then Complex.I^(turns u)/2^(places u) else 0 := by
  by_cases hv : matchesAll t s j u
  · rw [piece,if_pos hv]
    simp only [atom,hv _,ite_true,prod_div_distrib,prod_pow_eq_pow_sum,turns,places]
  · rw [piece,if_neg hv]
    unfold matchesAll at hv
    push Not at hv
    obtain ⟨i,hi⟩ := hv
    exact prod_eq_zero (mem_univ i) (by simp [atom,hi])

noncomputable def value (t : Digits.Data) (s : ℕ) (j : Choices k p) :=
  (∏ i, coeff t s (j i).val) * (t.arg.val (2^p))^(total j)

theorem piece_sum (h : Valid t s p) (j : Choices k p) :
    ∑ u : Positions (used j) p, piece t s j u = value t s j := by
  unfold piece used
  rw [←Fintype.prod_sum (κ:=fun _ => Digit p)
        (fun i : Fin (k+total j) => atom t s j i.val), Fin.prod_univ_add]
  simp [atom_sum h,value]

theorem piece_norm (j : Choices k p) (u : Positions n p) :
    ‖piece t s j u‖ ≤ 1 / 2^(places u) := by
  rw [weight]
  split
  · simp
  · rw [norm_zero];positivity

theorem coeff_norm (ht : Valid t s p) (j : ℕ) : ‖coeff t s j‖ ≤ 1 := by
  unfold coeff
  split
  next hj => exact (ht.table j hj).trans (by norm_num)
  next => simp

theorem value_norm (h : Valid t s p) (j : Choices k p) : ‖value t s j‖ ≤ 1 := by
  rw [value,norm_mul,norm_prod,norm_pow]
  exact mul_le_one₀ (prod_le_one (by intros;positivity) (fun _ _ => coeff_norm h _))
    (by positivity) (pow_le_one₀ (by positivity) (h.short.trans (by norm_num)))

end Reciprocal

end UnitaryQFT.Preprocessing.Wired
