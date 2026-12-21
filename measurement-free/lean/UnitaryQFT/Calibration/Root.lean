import UnitaryQFT.Calibration.Algebra
import UnitaryQFT.Classical.RadPhase

/-! A dyadic approximation to exp(2πi/2^s). We round down at each
square root and choose the last coordinate inside the unit disk.
All computations in the algorithm use integers. -/
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT Exact Finset
open scoped ComplexConjugate

variable {s n d m k : ℕ}
namespace Root

def cosine (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => Nat.sqrt (2*D*D + D*cosine D j)

def sine (D n : ℕ) := Nat.sqrt ((2*D)^2 - (cosine D n)^2)

variable {D : ℕ}

theorem cosine_le (D n : ℕ) : cosine D n ≤ 2*D := by
  induction n with
  | zero => simp [cosine]
  | succ n ih =>
    rw [cosine]
    exact (Nat.sqrt_le_sqrt (show 2*D*D + D*cosine D n ≤ 2*D*(2*D) by
      nlinarith [Nat.mul_le_mul_left D ih])).trans_eq (Nat.sqrt_eq _)

theorem disk (D n : ℕ) : (cosine D n)^2 + (sine D n)^2 ≤ (2*D)^2 := by
  have ha := Nat.pow_le_pow_left (cosine_le D n) 2
  have hb : (sine D n)^2 ≤ (2*D)^2-(cosine D n)^2 := by
    rw [sq (sine D n)]
    exact Nat.sqrt_le _
  omega

theorem sine_le (D n : ℕ) : sine D n ≤ 2*D := by
  have := disk D n
  nlinarith

theorem sqrt_lower (x : ℕ) : (x.sqrt : ℝ)^2 ≤ x := by
  rw [sq]
  exact_mod_cast Nat.sqrt_le x

theorem sqrt_upper (x : ℕ) : (x:ℝ) < ((x.sqrt:ℝ)+1)^2 := by
  exact_mod_cast Nat.lt_succ_sqrt' x

theorem cosine_accuracy (D n : ℕ) :
    (cosine D n:ℝ) ≤ D * Rad.root n ∧ D * Rad.root n ≤ (cosine D n:ℝ) + n := by
  induction n with
  | zero => simp [cosine,Rad.root]
  | succ n ih =>
    let N := 2*D*D + D*cosine D n
    have hu : (D * Rad.root (n+1))^2 = (D:ℝ)^2 * (2+Rad.root n) := by
      rw [mul_pow,Rad.root_sq]
    have hn : (N:ℝ) = 2*D*(D:ℝ) + D*(cosine D n:ℝ) := by unfold N; push_cast; rfl
    have hl : (D:ℝ) ≤ N.sqrt+1 := by
      have hh := sqrt_upper N
      rw [hn] at hh
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (Nat.cast_nonneg (cosine D n))]
    have hp : (0:ℝ) ≤ D*Rad.root (n+1) := mul_nonneg (by positivity) (Rad.root_nonneg _)
    rw [cosine,Nat.cast_succ]
    change (N.sqrt:ℝ) ≤ _ ∧ _ ≤ (N.sqrt:ℝ) + _
    constructor
    · apply le_of_sq_le_sq _ hp
      rw [hu]
      apply (sqrt_lower N).trans
      rw [hn]
      nlinarith [mul_le_mul_of_nonneg_left ih.1 (Nat.cast_nonneg (α:=ℝ) D)]
    · apply le_of_sq_le_sq _ (by positivity)
      rw [hu]
      have hh := sqrt_upper N
      rw [hn] at hh
      nlinarith [mul_le_mul_of_nonneg_left ih.2 (Nat.cast_nonneg (α:=ℝ) D),
        mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) n)]

theorem square_loss (D n : ℕ) :
    (2*(D:ℝ))^2 - (4*D+1) ≤ (cosine D n:ℝ)^2 + (sine D n:ℝ)^2 := by
  have h := sqrt_upper ((2*D)^2-(cosine D n)^2)
  rw [Nat.cast_sub (Nat.pow_le_pow_left (cosine_le D n) 2)] at h
  change _ < ((sine D n:ℝ)+1)^2 at h
  push_cast at h
  have hs : (sine D n:ℝ) ≤ 2*D := by exact_mod_cast sine_le D n
  nlinarith

end Root
end UnitaryQFT.Preprocessing.Calibration
