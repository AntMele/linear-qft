import LinearQFT.Control.Routing

/-! A bound including seed preparation, both reads of every batch,
the final discard, every block and the full output permutation. -/

namespace LinearQFT.Control
open Scaling Blocks Uniform Factory

variable {n b h L p B Q K : ℕ}

theorem run_cost (hp : 0 < p) (hh : 0 < h) (hB : B*(4*h) ≤ 2*Q+4*h) :
    runEffort p h B ≤ 4*h*p^2 + ((2*Q+4*h)*p + 4*h*p) := by
  have he : h*(p*(p+1)+1) ≤ 4*h*p^2 := by
    have := Nat.mul_le_mul_left h (show p*(p+1)+1 ≤ 4*p^2 by nlinarith)
    nlinarith
  have hf : h*(p+1)+1 ≤ 4*h*p := by nlinarith
  have hg : B*(h*(p+1)+1) ≤ (2*Q+4*h)*p :=
    (Nat.mul_le_mul_left B hf).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right p hB)
  exact Nat.add_le_add he (Nat.add_le_add hg (by omega))

def stepFactor (K : ℕ) := K^3+2*K^2+19

theorem cost (l : Layout b n L) (s : Sizes n (copies L) (2*b) (4*h) K)
    (h2 : bits n^2 ≤ n) (h3 : bits n^3 ≤ n) :
    totalEffort n b L h ≤ stepFactor K * n := by
  have hpos : 0 < h := by have := s.batch; omega
  have hr := rounds_cost (copies L) hpos
  rw [rounds_integer _ hpos] at hr
  have hc := run_cost s.positive hpos hr
  have hm := s.mp_linear h2
  have hg := s.mpp.trans (Nat.mul_le_mul_left _ h3)
  have he : L*(b+1) ≤ 6*n := by
    have := l.dimensions
    exact (Nat.mul_le_mul (show L ≤ copies L by unfold copies; omega)
      (show b+1 ≤ 2*b by omega)).trans s.total
  unfold totalEffort stepFactor
  nlinarith [s.total]

end LinearQFT.Control
