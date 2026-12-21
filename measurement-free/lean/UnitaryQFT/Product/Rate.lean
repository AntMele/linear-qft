import UnitaryQFT.Product.Unconditional

/-! Quantitative rate in terms of the full number of bits in the
recursive array. Once the depth exceeds the logarithm of the base
size, the weight guaranteed by the test loses thirteen powers of
the logarithm. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Sample
open Finset Matrix
open scoped Classical
variable {M p a j t n u v : ℕ} [NeZero M] [NeZero p]

def bitCount (N : ℕ) := 4*N*Fintype.card (coordinate N)

def overhead (N : ℕ) := 25000000000 * (2^80 * digits N)^13

theorem overhead_bound (N : ℕ) :
    4*Fintype.card (coordinate N)*loss (scale N) (scale N ^12) ≤ overhead N := by
  have hq : 1 ≤ scale N := (show 1 ≤ 1048576 by decide).trans (scale_min N)
  rw [card_coordinate]
  calc
    _ ≤ 4*(2*scale N)^10*(6100000*scale N^41) :=
      Nat.mul_le_mul_left _ (loss_bound hq)
    _ = 24985600000*scale N^51 := by ring
    _ ≤ overhead N := by
      have hh := Nat.pow_le_pow_right hq (by decide : 51 ≤ 4*13)
      rw [pow_mul] at hh
      exact Nat.mul_le_mul (by decide) (hh.trans (Nat.pow_le_pow_left (scale_upper N) _))

omit [NeZero p] in
theorem rate (hj : 4*a*p < 2^j) :
    bitCount (span a j*p) / overhead (span a j*p) ≤ capacity (span a j*p) j := by
  let N := span a j*p
  have he : N < 4^j := by
    calc
      _ = 4*a*p*2^j := by unfold N span half; ring
      _ < 2^j*2^j := Nat.mul_lt_mul_of_pos_right hj (by positivity)
      _ = _ := by rw [← mul_pow]; rfl
  have hs : 1 ≤ scale N := (show 1 ≤ 1048576 by decide).trans (scale_min N)
  have hc : 0 < 4*Fintype.card (coordinate N) := by rw [card_coordinate]; positivity
  have hd : 0 < loss (scale N) (scale N ^12) := by unfold loss Net.penalty; positivity
  have hh : bitCount N / overhead N ≤ N / loss (scale N) (scale N ^12) := by
    apply (Nat.div_le_div_left (overhead_bound N) (Nat.mul_pos hc hd)).trans
    rw [show bitCount N = 4*Fintype.card (coordinate N)*N by unfold bitCount; ring]
    rw [Nat.mul_div_mul_left _ _ hc]
  exact le_min (hh.trans ((Nat.div_le_self _ _).trans (by omega))) hh

theorem array_rate (hp : M+1 = 2^p) (ha : 0 < a) (hj : 4*a*p < 2^j) :
    (checks M p a j).kills (fun x y => wt p (span a j) x + wt p (span a j) y)
      (bitCount (span a j*p) / overhead (span a j*p)) := by
  intro x y he
  exact kills hp ha j x y (he.trans (rate hj))

theorem count_positions (p n : ℕ) :
    p * positions n (coordinate (n*p)) = bitCount (n*p) := by
  unfold positions bitCount
  ring

theorem count_seeds (p n : ℕ) :
    4 * (p * columns n (coordinate (n*p))) = 3 * bitCount (n*p) := by
  unfold columns bitCount
  ring

theorem inflation (N : ℕ) : overhead N ≤ overhead (bitCount N) := by
  have hc : 0 < Fintype.card (coordinate N) := by
    have hq : 1 ≤ scale N := (show 1 ≤ 1048576 by decide).trans (scale_min N)
    rw [card_coordinate]
    positivity
  have he : N ≤ bitCount N :=
    (show N ≤ 4*N by omega).trans (Nat.le_mul_of_pos_right _ hc)
  unfold overhead digits
  gcongr

/-- At the indicated depth the logarithmic loss can be expressed in
terms of the actual number of array bits, including the block size. -/
theorem screen_bits (hp : M+1 = 2^p) (ha : 0 < a) (hj : 4*a*p < 2^j)
    (ht : let D := p * positions (span a j) (coordinate (span a j*p))
          u+v ≤ D / overhead D)
    (x y : Grid M (Fin (span a j) × coordinate (span a j*p))) :
    let F := checks M p a j
    screens F.Aᵀ F.Bᵀ (cut M p (span a j) u) (cut M p (span a j) v)
      (F.Uᵀ *ᵥ x) (F.Vᵀ *ᵥ y) := by
  apply screens_sparse hp ha
  rw [count_positions] at ht
  have hd : 0 < overhead (span a j*p) := by unfold overhead digits; positivity
  exact ht.trans ((Nat.div_le_div_left (inflation _) hd).trans (rate hj))

end UnitaryQFT.Product.Cyclic.Sample
