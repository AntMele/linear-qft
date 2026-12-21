import UnitaryQFT.Recenter.Normalization

/-! Each row of the digit table has a common power-of-two
denominator. All the rescalings are integer shifts. -/
namespace UnitaryQFT.Preprocessing.Calibration.Recenter
open LinearQFT Exact Finset
open Exact.Run

variable {s n d m k p v : ℕ}

variable {a : Poly s}

theorem normalized (h : Ready p v a d) (hs : 2 ≤ s) (j : ℕ) :
    ‖U a d p j‖ ≤ 1/4 := by
  have hp := order h
  unfold U
  rw [norm_mul,norm_div,norm_pow,norm_pow,Complex.norm_natCast]
  push_cast
  rw [←pow_mul,←pow_mul]
  by_cases hj : j = 0
  · subst j
    rw [mul_zero,mul_zero,pow_zero,div_one]
    refine (mul_le_mul_of_nonneg_left (b_zero h hs) (by positivity)).trans ?_
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    calc
      (2:ℝ)^(p*32) * (2 * 2^(p+p)) * 4 = 2^(p*32+1+(p+p)+2) := by
        simp only [pow_add,pow_one]
        ring
      _ ≤ 2^(128*p) := pow_le_pow_right₀ (by norm_num) (by omega)
  · refine (mul_le_mul_of_nonneg_left (b_other h j hj) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    calc
      (2:ℝ)^(p*32)*2^(p+s*(j+1))*4 = 2^(p*32+(p+s*(j+1))+2) := by
        rw [pow_add _ _ 2,pow_add _ (p*32)]
        ring
      _ ≤ 2^(p*(64*j)) := by
        refine pow_le_pow_right₀ (by norm_num) ?_
        have h₁ : p ≤ p*j := Nat.le_mul_of_pos_right _ (by omega)
        have h₂ : s*j ≤ p*j := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.mul_add s j, mul_one,←Nat.mul_assoc p 64,mul_comm p 64,Nat.mul_assoc]
        omega

def places (s d p : ℕ) := d+centerBits s p*2^s
def padding (s p : ℕ) := 64*p*2^s
def denom (s d p : ℕ) := places s d p + padding s p

def signed (f : Row) (k j : ℕ) : Gaussian :=
  (Gaussian.ofInt (if j=0 then 1 else 0) |>.scale k).sub (f j)

def format (s d p : ℕ) (f : Row) : Row :=
  write (2^s) fun j =>
    (signed f (places s d p) j).scale (32*p + (padding s p - 64*p*j))

def table (a : Poly s) (d p : ℕ) :=
  format s d p (rows a (dyadic s p) (centerBits s p) 0 (2^s))

theorem signed_correct (f : Row) (k j : ℕ) :
    (signed f k j).val k = defect (fun i => (f i).val k) j := by
  rw [signed,Gaussian.val_sub,defect]
  have he (r : ℤ) : ((Gaussian.ofInt r).scale k).val k = r := by
    simpa [Gaussian.val_ofInt] using Gaussian.val_scale (Gaussian.ofInt r) 0 k
  rw [he]
  split <;> simp

theorem shift_correct (z : Gaussian) (k w p j : ℕ) (h : 64*p*j ≤ w) :
    (z.scale (32*p+(w-64*p*j))).val (k+w) =
      ((2^p:ℕ):ℂ)^32 / ((2^p:ℕ):ℂ)^(64*j) * z.val k := by
  have he (u : ℕ) : (z.scale u).num = z.num * 2^u := by
    simp [Gaussian.scale,Gaussian.num]; ring
  rw [Gaussian.val,he,Gaussian.val,pow_add _ k,pow_add _ (32*p)]
  push_cast
  rw [←pow_mul,←pow_mul,mul_comm p 32,
    show p*(64*j) = 64*p*j by ring]
  have hx : (2:ℂ)^w = 2^(w-64*p*j)*2^(64*p*j) := by
    rw [←pow_add,Nat.sub_add_cancel h]
  rw [hx]
  field_simp

theorem table_correct (a : Poly s) (d p : ℕ) {j : ℕ} (hj : j < 2^s) :
    (table a d p j).val (denom s d p) = U a d p j := by
  rw [table,format,read_lt _ hj,denom,shift_correct _ _ (padding s p) p j
    (Nat.mul_le_mul_left _ hj.le),signed_correct]
  rfl

end UnitaryQFT.Preprocessing.Calibration.Recenter
