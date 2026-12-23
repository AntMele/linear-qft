import HexagonV2.Calibration.Bisection

/-!
# Width of a coefficient in the quadratic tower

A coefficient of width b is an integer of absolute value at most 2^b
over a power of two of exponent at most b. At a fixed tower level all
coefficients can share the same denominator. This avoids compounding
denominators every time the multiplication algorithm adds two entries.
-/

namespace HexagonV2.Calibration
open LinearQFT UnitaryQFT HexagonV2.Correction Finset

open UnitaryQFT.Preprocessing

variable {b c d e n : ℕ}

def Binary (x : ℚ) (d b : ℕ) :=
  d ≤ b ∧ ∃ a : ℤ, |a| ≤ 2^b ∧ x = (a:ℚ)/2^d

namespace Binary
variable {x y : ℚ}

theorem mono (hx : Binary x d b) (h : b ≤ c) : Binary x d c := by
  obtain ⟨hd,a,ha,rfl⟩ := hx
  exact ⟨hd.trans h,a,ha.trans (pow_le_pow_right₀ (by decide) h),rfl⟩

theorem promote (hx : Binary x d b) (e : ℕ) : Binary x (d+e) (b+e) := by
  obtain ⟨hd,a,ha,rfl⟩ := hx
  refine ⟨by omega,a*2^e,?_,?_⟩
  · rw [abs_mul,abs_pow,abs_of_pos (by decide : (0:ℤ)<2),pow_add]
    exact mul_le_mul_of_nonneg_right ha (by positivity)
  · push_cast
    rw [pow_add]
    field_simp

theorem add (hx : Binary x d b) (hy : Binary y d b) : Binary (x+y) d (b+1) := by
  obtain ⟨hd,a,ha,rfl⟩ := hx
  obtain ⟨_,a',ha',rfl⟩ := hy
  refine ⟨by omega,a+a',?_,?_⟩
  · rw [pow_succ]
    exact (abs_add_le ..).trans (by omega)
  · push_cast; ring

theorem neg (hx : Binary x d b) : Binary (-x) d b := by
  obtain ⟨hd,a,ha,rfl⟩ := hx
  exact ⟨hd,-a,by simpa using ha,by push_cast; ring⟩

theorem mul (hx : Binary x d b) (hy : Binary y e c) : Binary (x*y) (d+e) (b+c) := by
  obtain ⟨hd,a,ha,rfl⟩ := hx
  obtain ⟨he,a',ha',rfl⟩ := hy
  refine ⟨by omega,a*a',?_,?_⟩
  · rw [abs_mul,pow_add]
    exact mul_le_mul ha ha' (abs_nonneg _) (by positivity)
  · push_cast
    rw [pow_add,div_mul_div_comm]

theorem zero (h : d ≤ b) : Binary 0 d b :=
  ⟨h,0,by simp,by simp⟩

theorem one (b : ℕ) : Binary 1 0 b :=
  ⟨Nat.zero_le _,1,by simpa using (one_le_pow₀ (by decide : (1:ℤ) ≤ 2) (n:=b)),by simp⟩

theorem two : Binary 2 0 1 := ⟨by decide,2,by decide,by norm_num⟩

end Binary

def Fits : {n : ℕ} → Rad n → ℕ → ℕ → Prop
  | 0, x,d,b => Binary (Rad.base x) d b
  | _+1,x,d,b => Fits x.1 d b ∧ Fits x.2 d b

/-- Extra numerator bits needed by a product of two height-n elements. -/
def growth : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * growth n + 3

theorem growth_eq (n : ℕ) : growth n + 3 = 3*2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [growth,pow_succ]; omega

namespace Fits

variable {x y : Rad n}

theorem den (hx : Fits x d b) : d ≤ b := by
  induction n with
  | zero => exact (show Binary (Rad.base x) d b from hx).1
  | succ n ih => exact ih (x:=x.1) hx.1

theorem mono (hx : Fits x d b) (h : b ≤ c) : Fits x d c := by
  induction n with
  | zero => exact Binary.mono hx h
  | succ n ih => exact ⟨ih hx.1,ih hx.2⟩

theorem promote (hx : Fits x d b) (e : ℕ) : Fits x (d+e) (b+e) := by
  induction n with
  | zero => exact Binary.promote hx _
  | succ n ih => exact ⟨ih hx.1,ih hx.2⟩

theorem plus (hx : Fits x d b) (h : e ≤ c) : Fits x (d+e) (b+c) :=
  (hx.promote e).mono (by omega)

theorem plus_left (hx : Fits x d b) (h : e ≤ c) : Fits x (e+d) (c+b) := by
  rw [add_comm e,add_comm c]; exact hx.plus h

theorem rat {z : ℚ} (hz : Binary z d b) : Fits (Rad.rat (n:=n) z) d b := by
  induction n generalizing z with
  | zero => exact hz
  | succ n ih => exact ⟨ih hz,ih (Binary.zero hz.1)⟩

theorem tower (k : ℕ) (hk : k ≤ n) : Fits (Rad.tower k hk) 0 0 := by
  induction n with
  | zero => exact Binary.zero le_rfl
  | succ n ih =>
    rw [Rad.tower]
    split
    · exact ⟨ih ‹_›,rat (Binary.zero le_rfl)⟩
    · exact ⟨rat (Binary.zero le_rfl),rat (Binary.one _)⟩

theorem add (hx : Fits x d b) (hy : Fits y d b) : Fits (x+y) d (b+1) := by
  induction n with
  | zero => exact Binary.add hx hy
  | succ n ih => exact ⟨ih hx.1 hy.1,ih hx.2 hy.2⟩

theorem neg (hx : Fits x d b) : Fits (-x) d b := by
  induction n with
  | zero => exact Binary.neg hx
  | succ n ih => exact ⟨ih hx.1,ih hx.2⟩

theorem sub (hx : Fits x d b) (hy : Fits y d b) : Fits (x-y) d (b+1) :=
  hx.add hy.neg

theorem radicand (n : ℕ) : Fits (Rad.squareRootRadicand n) 0 2 :=
  (rat Binary.two).add ((tower n le_rfl).mono (by decide : 0 ≤ 1))

theorem mul (hx : Fits x d b) (hy : Fits y e c) : Fits (x*y) (d+e) (b+c+growth n) := by
  induction n generalizing b c d e with
  | zero => exact Binary.mul (b:=b) (c:=c) hx hy
  | succ n ih =>
    have hp := ih (x:=x.1) (y:=y.1) hx.1 hy.1
    have hq := ih (x:=x.2) (y:=y.2) hx.2 hy.2
    have hr := ih hq (radicand n)
    have hu := ih (x:=x.1) (y:=y.2) hx.1 hy.2
    have hv := ih (x:=x.2) (y:=y.1) hx.2 hy.1
    rw [growth]
    exact ⟨(((hp.mono (by omega : b+c+growth n ≤ b+c+growth n+2+growth n)).add hr).mono
      (by omega)),(hu.add hv).mono (by omega)⟩

end Fits

end HexagonV2.Calibration
