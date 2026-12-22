import UnitaryQFT.Crossing.Probability

/-! We combine the probability of a crossing with the two factors extracted from the kernels. The remaining probability needs only one comparison in every bin. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Crossing

open Inverse Sampling
variable {q p l k m n d s r a b i j K H : ℕ}


def price (p i : ℕ) := if i ≤ 2*p then 4*p+3-i else i+1
def excess (p i : ℕ) := if i ≤ 2*p then 0 else i-(2*p+1)
def debit (p q : ℕ) := q/2-(4*p+3)
def bits (p i q : ℕ) := if i ≤ 2*p then q else q+2*p-i
def quota (q d : ℕ) := min d (2^(q/2))

theorem price_ge (p i : ℕ) : i+1 ≤ price p i := by
  unfold price;split <;> omega

theorem price_le (hl : 4*p+3 ≤ q/2) (hi : i < q) : price p i ≤ q := by
  unfold price;split <;> omega

theorem bits_le (p i q : ℕ) : bits p i q ≤ q := by
  unfold bits;split <;> omega

theorem debit_eq (hl : 4*p+3 ≤ q/2) (i : ℕ) :
    i + price p i + debit p q = q/2 + 2 * excess p i := by
  unfold debit price excess
  split <;> omega

theorem quota_le (hx : s < 2^i) (p q : ℕ) :
    quota q (2^i+s) ≤ 2^price p i := by
  refine (min_le_left _ _).trans (le_trans ?_ (Nat.pow_le_pow_right (by decide) (price_ge p i)))
  rw [pow_succ];omega

theorem coefficient (hl : 4*p+3 ≤ q/2) (i d : ℕ) :
    (quota q d:ℂ)/2^(price p i) / 2^i / 2^debit p q =
      (weight q d:ℂ) / (2^(excess p i))^2 := by
  rw [div_div,div_div,←pow_add,←pow_add,show price p i + (i + debit p q) = i+price p i + debit p q by omega,debit_eq hl]
  rw [weight,quota]
  rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_pow,Complex.ofReal_ofNat]
  rw [div_div,pow_add,mul_comm 2 (excess p i),pow_mul]

theorem length (hi : i < q) (hl : 2*p < i) :
    (2:ℝ)^(bits p i q)*2^i = 2^q * (2^p)^2 := by
  rw [←pow_add,←pow_mul,←pow_add]
  exact congrArg ((2:ℝ)^·) (by unfold bits;rw [if_neg (by omega)];omega)

theorem extracted (hi : i < q) (hl : 2*p < i) :
    (2:ℂ)*2^(bits p i q)/2^q = 1/2^(excess p i) := by
  rw [div_eq_div_iff (by norm_num) (by norm_num),one_mul,←pow_succ',←pow_add]
  exact congrArg ((2:ℂ)^·) (by unfold bits excess;split <;> omega)

end Crossing

end UnitaryQFT.Preprocessing.Wired
