import UnitaryQFT.Calibration.Beta

/-! Integer arithmetic in ℤ[X]/(X^(2^s) - 1). The denominator is a
power of two and travels separately from the coefficient array. -/
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT Exact Finset
open scoped ComplexConjugate

variable {s n d m k : ℕ}

def product (a b : Poly s) : Poly s := fun i => ∑ j, a j * b (i-j)
def reflect (a : Poly s) : Poly s := fun i => a (-i)
def linear (r t : ℤ) (a b : Poly s) : Poly s := fun i => r*a i + t*b i
def point (x : Word s) (r : ℤ) : Poly s := fun i => if x = i then r else 0
def size (a : Poly s) : ℤ := ∑ i, |a i|

theorem size_nonneg (a : Poly s) : 0 ≤ size a := sum_nonneg fun _ _ => abs_nonneg _

theorem entry_bound (a : Poly s) (i : Word s) : |a i| ≤ size a :=
  single_le_sum (f:=fun i => |a i|) (fun _ _ => abs_nonneg _) (mem_univ i)

theorem product_eval (a b : Poly s) (d m : ℕ) :
    eval (product a b) (d+m) = eval a d * eval b m := by
  rw [eval,eval,eval,div_mul_div_comm,pow_add]
  congr 1
  simp only [product,Int.cast_sum,Int.cast_mul,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight j) _ _ ?_
  intro i
  simp only [Equiv.subRight_apply]
  rw [show χ i = χ j * χ (i-j) from by rw [←χ_add,add_sub_cancel]]
  ring

theorem product_size (a b : Poly s) : size (product a b) ≤ size a * size b := by
  unfold size product
  refine (sum_le_sum (fun i _ => abs_sum_le_sum_abs _ _)).trans_eq ?_
  simp only [abs_mul]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact Fintype.sum_equiv (Equiv.subRight j) _ _ (fun _ => rfl)

theorem reflect_eval (a : Poly s) (d : ℕ) :
    eval (reflect a) d = conj (eval a d) := by
  simp only [eval,reflect,map_div₀,map_pow,map_ofNat,map_sum,map_mul,map_intCast]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg _) _ _ ?_
  intro i
  simp [χ_neg]

theorem reflect_size (a : Poly s) : size (reflect a) = size a :=
  Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)

theorem linear_eval (r t : ℤ) (a b : Poly s) (d : ℕ) :
    eval (linear r t a b) d = r * eval a d + t * eval b d := by
  simp only [eval,linear,Int.cast_add,Int.cast_mul,add_mul,sum_add_distrib,
    mul_assoc,←mul_sum]
  ring

theorem linear_size (r t : ℤ) (a b : Poly s) :
    size (linear r t a b) ≤ |r| * size a + |t| * size b := by
  simp only [size,linear,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun i _ => (abs_add_le ..).trans_eq (by rw [abs_mul,abs_mul])

theorem point_eval (x : Word s) (r : ℤ) (d : ℕ) :
    eval (point x r) d = r * χ x / 2^d := by
  simp [eval,point,ite_mul]

theorem point_size (x : Word s) (r : ℤ) : size (point x r) = |r| := by
  simp [size,point,apply_ite abs]

theorem eval_shift (a : Poly s) (d k : ℕ) :
    eval a (d+k) = eval a d / 2^k := by
  rw [eval,eval,pow_add,div_div]

theorem size_mass (a : Poly s) (d : ℕ) : mass a d = (size a:ℝ) / 2^d := by
  simp only [mass,size,Int.cast_sum,Int.cast_abs]

end UnitaryQFT.Preprocessing.Calibration
