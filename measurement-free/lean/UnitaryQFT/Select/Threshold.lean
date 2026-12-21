import UnitaryQFT.Select.Bound
import UnitaryQFT.Product.PaperSizes

/-! Address widths and the maximum number of long lookups in the inverse-power expansion. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Select

open BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u : ℕ}

variable {c : Machine}

open Filter Product.Cyclic.Fixed


def slots (p : ℕ) := 2^p/p + 1
def cutoff (p : ℕ) := 6*(Nat.log 2 p+2)
def smallWidth (p : ℕ) := 3+2*cutoff p
def quota (p : ℕ) := 2*2^p / 2^cutoff p

theorem slots_pos (p : ℕ) : 0 < slots p := by unfold slots;exact Nat.succ_pos _

theorem slots_space (p : ℕ) : slots p*p ≤ 2*2^p := by
  have := Nat.div_mul_le_self (2^p) p
  have := Nat.lt_two_pow_self (n:=p)
  unfold slots
  rw [add_mul,one_mul]
  omega

theorem threshold (hp : 1 ≤ p) : (p+2)^6 ≤ 2^cutoff p := by
  have hh : p < 2^(Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hw : p+2 ≤ 2^(Nat.log 2 p+2) := by
    rw [show Nat.log 2 p+2 = Nat.log 2 p+1+1 by omega, pow_succ]
    omega
  unfold cutoff
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hw _

theorem quota_bound (hp : 1 ≤ p) : quota p * (p+2)^6 ≤ 2*2^p :=
  (Nat.mul_le_mul_left _ (threshold hp)).trans (Nat.div_mul_le_self _ _)

theorem large_space (hp : 5 ≤ p) : (slots p+quota p)*(3+p+2) ≤ 2^(3+p) := by
  have h := (Nat.mul_le_mul_left (quota p) ((Nat.le_add_right p 2).trans
    (Nat.le_self_pow (by decide : 6 ≠ 0) _))).trans (quota_bound (p:=p) (by omega))
  calc
    _ ≤ (slots p + quota p)*(2*p) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*(slots p*p + quota p*p) := by ring
    _ ≤ _ := by rw [pow_add]; have := slots_space p; omega

theorem growth (A : ℕ) : ∀ᶠ p : ℕ in atTop, A * (p+2)^16 < 2^p := by
  have ht : Tendsto (fun p : ℕ => 2^p) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.lt_two_pow_self.le) tendsto_id
  filter_upwards [ht.eventually (paper_growth A)] with p h
  rwa [Nat.log_pow (by decide)] at h

theorem small_power (hp : 1 ≤ p) : 2^smallWidth p ≤ 8*4^12*p^12 := by
  have h := Nat.pow_log_le_self 2 (show p ≠ 0 by omega)
  rw [show smallWidth p = 3+ (2+Nat.log 2 p)*12 by unfold smallWidth cutoff;omega,
    pow_add, pow_mul, pow_add, mul_pow]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 12))).trans_eq
    (by ring)

end Select

end UnitaryQFT.Preprocessing.Wired
