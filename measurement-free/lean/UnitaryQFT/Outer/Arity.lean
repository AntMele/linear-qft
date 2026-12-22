import UnitaryQFT.SeedMaker.Tables

/-! A batch contains one pair for each word of the large transform. The total number of subwords is larger by a constant factor. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Outer

open Inner Encoder Arguments Pivots Calibration Payloads
open Filter Product.Cyclic.Fixed
variable {z : Setup} {p q s n C j b : ℕ}


def count (p : ℕ) := 2*(Dyadic.pairIndex p+1)

theorem positive (p : ℕ) : 0 < count p := by unfold count; omega

theorem packed (hp : 16 ≤ p) : Dyadic.wordWidth p * count p = 2^p :=
  Dyadic.pack_size hp

theorem word_bound (p : ℕ) : 256*(p+1) ≤ Dyadic.wordWidth p := by
  have hh := (Dyadic.word_range p).1
  rwa [←pow_succ',Nat.clog_pow _ _ (by decide)] at hh

theorem many (k : ℕ) : ∀ᶠ p in atTop, k*(p+2) ≤ count p := by
  have ht : Tendsto (fun p : ℕ => 2^p) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.lt_two_pow_self.le) tendsto_id
  filter_upwards [ht.eventually (paper_growth (512*k)),eventually_ge_atTop (16:ℕ)] with p h hp
  rw [Nat.log_pow (by decide)] at h
  have hq : 0 < Dyadic.wordWidth p := by unfold Dyadic.wordWidth; positivity
  apply Nat.le_of_mul_le_mul_left _ hq
  calc
    _ ≤ 512*(p+2)*(k*(p+2)) := Nat.mul_le_mul_right _ ((Dyadic.word_range p).2.trans (by omega))
    _ = 512*k*(p+2)^2 := by ring
    _ ≤ 512*k*(p+2)^16 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
    _ ≤ _ := h.le.trans_eq (packed hp).symm

theorem count_le (hp : 16 ≤ p) : count p ≤ 2^p :=
  (Nat.le_mul_of_pos_left _ (by have := word_bound p; omega : 0 < Dyadic.wordWidth p)).trans_eq
    (packed hp)

end Outer

end UnitaryQFT.Preprocessing.Wired
