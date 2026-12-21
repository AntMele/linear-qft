import UnitaryQFT.Compact.Build

/-! A promise of at most n marked records gives O(n) output slots. For m input slots the gate count is linear in the total length of the payloads and their addresses. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Compact

open BitPlans Encoder LinearQFT.Decoder
variable {m n d b k i w : ℕ}

variable {a : Ports m n d} {x : Marks m} {R : ℝ}

open LinearQFT.Expanders


namespace Machine
variable (c : Machine)

def ratio := (width c.net.reader 0 + 4)*(c.stretch+1)

theorem size_le (hn : 0 < n) : c.size n ≤ c.ratio*n := by
  apply (width_le _ _).trans
  have hh := Nat.le_mul_of_pos_right (width c.net.reader 0) hn
  unfold ratio
  ring_nf at hh ⊢
  omega

theorem start_le (h : 0 < m+n) : c.startSize m n ≤ c.ratio*(m+n) := by
  rw [startSize,index_eq]
  apply (width_le _ _).trans
  have hh := Nat.le_mul_of_pos_right (width c.net.reader 0) h
  unfold ratio
  ring_nf at hh ⊢
  omega

theorem steps_le {p : ℕ} (hm : m+n ≤ 2^p) :
    c.net.steps (c.top m n) ≤ c.net.reader.start+c.stretch+4+p := by
  have hh : Nat.clog 2 (m+c.stretch*n) ≤ c.stretch+p := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2),pow_add]
    calc
      _ ≤ (c.stretch+1)*(m+n) := by ring_nf;omega
      _ ≤ _ := Nat.mul_le_mul Nat.lt_two_pow_self hm
  unfold Network.steps top Encoder.index
  omega

def constant :=
  8*c.ratio*rate 1024 c.net.bits*(c.net.reader.start+c.stretch+5)

theorem bound {p : ℕ} (w : ℕ) (h : 0 < m+n) (hm : m+n ≤ 2^p) :
    c.bill m n w ≤ c.constant*(m+n)*(p+w+1) := by
  have hs := c.start_le h
  rw [startSize,index_eq] at hs
  have ht := c.steps_le hm
  unfold bill Network.charge constant
  rw [index_eq]
  calc
    _ ≤ 8*(c.ratio*(m+n)*rate 1024 c.net.bits*
        ((c.net.reader.start+c.stretch+5)*(p+w+1))) := by
      apply Nat.mul_le_mul_left
      refine Nat.mul_le_mul (Nat.mul_le_mul_right _ hs) ?_
      ring_nf at ht ⊢;omega
    _ = _ := by ring

end Machine

end Compact

end UnitaryQFT.Preprocessing.Wired
