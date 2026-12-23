import HexagonV2.Calibration.Moments
import HexagonV2.Overlap.Bounds

/-!
# The scalar from the overlap window

For the polynomial preprocessing construction the window and the entire
frequency grid can be enumerated. The computation uses positive and
negative frequencies in exactly the signed range of the physical test.
-/

namespace HexagonV2.Calibration
open LinearQFT UnitaryQFT HexagonV2.Correction Finset

open UnitaryQFT.Preprocessing HexagonV2.Overlap

variable {q t g : ℕ}

def windowSum (t : ℕ) (k : Word q) :=
  let z := (angleUnit q).power (4*k.val)
  ExactGram.sum (fun j => z.power j) (List.range (2^t))

theorem windowSum_val (t : ℕ) (k : Word q) :
    (windowSum t k).val = geom (2^t) k := by
  simp only [windowSum,ExactGram.val_sum _ _ List.nodup_range,List.toFinset_range,
    Scalar.val_power,angleUnit_pow,χ_turn,geom]
  push_cast
  rfl

def keep (t : ℕ) (k : Word q) : Rad (q+1) :=
  if min k.val (2^q-k.val) < 2^t then
    squared (windowSum t k) * Rad.rat ((2^q * 2^t:ℚ)⁻¹)
  else Rad.rat 0

def remaining (q t : ℕ) := byWord (s:=q) (keep t)

theorem remaining_val (ht : t ≤ q) :
    (remaining q t).val = retained (2^q) (2^t) := by
  rw [remaining,byWord_val,retained]
  refine sum_congr rfl fun k _ => ?_
  simp only [keep,signed_abs,Int.ofNat_lt,probability (Nat.pow_le_pow_right (by decide : 0 < 2) ht)]
  split <;> simp [squared_val,windowSum_val,Rad.val_rat,div_eq_mul_inv]

def windows (q t g : ℕ) := times (remaining q t) g

theorem windows_val (ht : t ≤ q) (g : ℕ) :
    (windows q t g).val = (1-loss (2^q) (2^t))^g := by
  rw [windows,times_val,remaining_val ht]
  have h := retained_loss (by positivity : 0 < 2^t) (Nat.pow_le_pow_right (by decide) ht)
  rw [eq_sub_of_add_eq h]

def frame (q t g : ℕ) := Rad.rat (7/8) * windows q t g

theorem frame_val (ht : t ≤ q) (g : ℕ) :
    (frame q t g).val = scalar (2^q) g (2^t) := by
  simp [frame,windows,times_val,remaining_val ht,Rad.val_rat,scalar]

theorem windows_error (p : ℕ) (ht : t ≤ q) (g : ℕ) :
    |(estimate p (windows q t g):ℝ) - (1-loss (2^q) (2^t))^g| ≤ 1/(2:ℝ)^p := by
  rw [← windows_val ht]
  apply estimate_error
  rw [windows,times_val,remaining_val ht]
  obtain ⟨hl,hu⟩ := retained_mem (by positivity : 0 < 2^t)
    (Nat.pow_le_pow_right (by decide) ht)
  exact ⟨pow_nonneg hl _,pow_le_one₀ hl hu⟩

end HexagonV2.Calibration
