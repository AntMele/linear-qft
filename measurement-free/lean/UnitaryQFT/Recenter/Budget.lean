import UnitaryQFT.Recenter.Scale

/-! The table fits in a linear bit budget, even with schoolbook
products. We absorb powers of p using the slack in Q^10 ≤ P. -/
namespace UnitaryQFT.Preprocessing.Calibration.Recenter
open LinearQFT Exact Finset
open Exact.Run

variable {s n d m k p v : ℕ}

variable {a : Poly s}

/-- This estimate applies at every subword width with Q^10 ≤ P. -/
theorem short (e d : ℕ) (he : e ≤ 5) :
    ∃ K : ℕ, ∀ {s p : ℕ}, s*10 ≤ p → (2^s)^e*(p+1)^d ≤ K*2^p := by
  obtain ⟨A,hA⟩ := poly_exp d
  refine ⟨2^d*A*2,fun {s p} hp => ?_⟩
  let t := p/2+1
  calc
    _ ≤ (2^s)^e*(2*t)^d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold t; omega) _)
    _ ≤ (2^s)^e*(2^d*(A*2^t)) := by
      rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hA _))
    _ = 2^d*A*2*2^(s*e+p/2) := by
      rw [pow_add _ (s*e),pow_mul,show t=p/2+1 from rfl,pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (by have := Nat.mul_le_mul_left s he; omega))

def width (s d p : ℕ) := (d+centerBits s p+70*p+s+10)*2^s

theorem lower (s d p : ℕ) :
    denom s d p + 4*p + s*2^s + 10 ≤ width s d p := by
  unfold denom padding places width
  have hh : 1 ≤ 2^s := Nat.one_le_pow _ _ (by decide)
  have := Nat.mul_le_mul_left (d+6*p+10) hh
  nlinarith

theorem upper (h : Ready p v a d) :
    width s d p ≤ (v+340)*(p+1)*2^s := by
  refine Nat.mul_le_mul_right _ ?_
  unfold centerBits Root.bits
  have := order h
  have := h.precision
  rw [add_mul]
  omega

theorem room (v : ℕ) :
    ∃ N : ℕ, ∀ {s d p : ℕ} {a : Poly s}, N ≤ p → Ready p v a d → width s d p * 2^s < 2^p := by
  obtain ⟨A,hA⟩ := short 2 2 (by decide)
  refine ⟨(v+340)*A,fun {s d p} {a} hp h => ?_⟩
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (p+1))
  calc
    _ ≤ (v+340)*(p+1)*2^s*2^s*(p+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (upper h))
    _ = (v+340)*((2^s)^2*(p+1)^2) := by ring
    _ ≤ (v+340)*(A*2^p) := Nat.mul_le_mul_left _ (hA (order h))
    _ < 2^p*(p+1) := by
      rw [←mul_assoc,mul_comm _ (p+1)]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hp) (by positivity)

theorem intermediate (h : Ready p v a d) (i : ℕ) (hn : n ≤ 2^s) (j : ℕ) :
    (rows a (dyadic s p) (centerBits s p) i n j).Fits (width s d p) := by
  let z := dyadic s p
  let k := centerBits s p
  by_cases hj : j < n
  · have hb := row_bits h (show ‖z.val k‖ ≤ 1 from Root.contract _ _) i hn j hj
    have hw : d+k*n+(p+s*n) ≤ width s d p := by
      have hh := lower s d p
      unfold denom places at hh
      unfold k
      have := Nat.mul_le_mul_left (centerBits s p) hn
      have := Nat.mul_le_mul_left s hn
      omega
    exact ⟨hb.1.trans (pow_le_pow_right₀ (by decide) hw),
      hb.2.trans (pow_le_pow_right₀ (by decide) hw)⟩
  · cases n with
    | zero => simp [rows,Gaussian.Fits,Gaussian.ofInt]
    | succ n => simp [rows,read_ge _ (le_of_not_gt hj),Gaussian.Fits,Gaussian.ofInt]

end UnitaryQFT.Preprocessing.Calibration.Recenter
