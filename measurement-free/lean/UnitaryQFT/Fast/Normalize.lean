import UnitaryQFT.Fast.Iterate

/-! Scale a nonzero radicand into [1/4,1] by an even number
of bits. Eight extra bits will suffice to determine the exact
integer square root with one final comparison. -/
namespace UnitaryQFT.Preprocessing.Fast
open Finset
open Exact.Run

variable {a b k n t d : ℕ}
namespace Newton

variable {X x y : ℕ}

def count (k : ℕ) := k.log2+3
def exponent (X : ℕ) := X.log2/2+1
def scaled (k X : ℕ) := X <<< (k-2*exponent X)

theorem final_error (_hk : 0 < k) : cap (2^k) (count k) ≤ 64/(2:ℝ)^k := by
  refine max_le ?_ le_rfl
  calc
    _ ≤ (3/4:ℝ)^(4*k) := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      rw [count,show k.log2+3 = 2+(k.log2+1) by omega,pow_add]
      exact Nat.mul_le_mul_left _ (Nat.lt_log2_self (n:=k)).le
    _ ≤ ((1:ℝ)/2)^k := by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := by
      rw [div_pow,one_pow]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem exponent_le (hX : X ≤ 2^n) : 2*exponent X ≤ n+8 := by
  by_cases hx : X = 0
  · subst X; simp [exponent]
  have he := (Nat.log2_lt hx).mpr (hX.trans_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)))
  unfold exponent
  omega

theorem scaled_value (h : 2*exponent X ≤ k) :
    val k (scaled k X) = X/(2:ℝ)^(2*exponent X) := by
  rw [val,scaled,Nat.shiftLeft_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  conv => lhs; rhs; rw [← Nat.sub_add_cancel h,pow_add]
  field_simp

theorem normalized (hX : X ≤ 2^n) (hx : X ≠ 0) : Input (n+8) (scaled (n+8) X) := by
  have hl : 2^(2*exponent X) ≤ 4*X := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.log2_self_le hx))
    rw [show 4=2^2 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold exponent; omega)
  have hu : X ≤ 2^(2*exponent X) :=
    Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by unfold exponent; omega))
  constructor
  · omega
  · rw [scaled_value (exponent_le hX),div_le_div_iff₀ (by norm_num) (by positivity),one_mul,
      mul_comm (X:ℝ)]
    exact_mod_cast hl
  · rw [scaled_value (exponent_le hX),div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hu

def iterate (k X : ℕ) := sequence k (scaled k X) (count k)
def estimate (k X y : ℕ) := (scaled k X*y) >>> (2*k-exponent X)
noncomputable def target (k X y : ℕ) := (↑(scaled k X*y):ℝ)/2^(2*k-exponent X)

theorem identity (h : 2*exponent X ≤ k) (y : ℕ) :
    (X:ℝ) - target k X y ^ 2 = X * residual (val k (scaled k X)) (val k y) := by
  rw [scaled_value h,residual,target,scaled,Nat.shiftLeft_eq,val]
  push_cast
  let u := exponent X
  have h₀ : (2:ℝ)^(2*k-u) = 2^(k-2*u)*2^u*2^k := by
    rw [←pow_add,←pow_add,show k-2*u+u+k=2*k-u by unfold u; omega]
  rw [h₀, mul_comm 2 (exponent X),pow_mul _ (exponent X)]
  field_simp
  ring

end Newton
end UnitaryQFT.Preprocessing.Fast
