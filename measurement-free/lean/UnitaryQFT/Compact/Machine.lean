import UnitaryQFT.Compact.Pad
import UnitaryQFT.Encoder.Choose

/-! The circuit is defined for all inputs. Its guarantee of lossless compaction requires only an upper bound on the number of marked records. -/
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


structure Machine where
  net : Network
  stretch : ℕ
  slack : 1 ≤ μ * stretch

theorem machine : Nonempty Machine := by
  obtain ⟨r⟩ := network
  obtain ⟨t,ht⟩ := exists_nat_gt (μ⁻¹)
  exact ⟨⟨r,t,by rw [mul_comm];exact (div_le_iff₀ mu_pos).mp (by simpa using ht.le)⟩⟩

namespace Machine
variable (c : Machine)

def bottom (n : ℕ) := Encoder.index c.net.reader (c.stretch*n)
def top (m n : ℕ) := Encoder.index c.net.reader (m+c.stretch*n)
def gap (m n : ℕ) := c.top m n - c.bottom n
def size (n : ℕ) := c.net.slotsAt (c.bottom n)
def startSize (m n : ℕ) := c.net.slotsAt (c.bottom n+c.gap m n)

theorem index_eq (m n : ℕ) : c.bottom n + c.gap m n = c.top m n := by
  have hc := Nat.clog_mono_right 2 (Nat.le_add_left (c.stretch*n) m)
  unfold gap bottom top Encoder.index
  omega

theorem first (m n : ℕ) : m ≤ c.startSize m n := by
  rw [startSize,index_eq]
  exact (Nat.le_add_right _ _).trans (Encoder.index_le c.net.reader _)

theorem second (m n : ℕ) : c.size n ≤ c.startSize m n :=
  c.net.slots_mono (Nat.le_add_right _ _)

theorem room (n : ℕ) : (n:ℝ) ≤ μ*c.size n := by
  calc
    _ ≤ μ*c.stretch*n := le_mul_of_one_le_left (by positivity) c.slack
    _ = μ*(↑(c.stretch*n):ℝ) := by rw [Nat.cast_mul,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (index_le _ _)) mu_pos.le

def shrink (n : ℕ) (x : Records m w) : Records (c.size n) w :=
  c.net.pack (c.bottom n) (c.gap m n) (pad (c.startSize m n) x)

def expand (m n : ℕ) (z : Marks m × Words (c.size n) b) : Words m b :=
  cut (c.first m n) (c.net.reply (c.bottom n) (c.gap m n) (liftAt z.1,z.2))

theorem works (n : ℕ) (x : Records m w) (h : (support x.1).card ≤ n) :
    Preserves (b:=b) x (c.shrink n x) (fun t => c.expand m n (x.1,t)) := by
  refine (padded (b:=b) (c.first m n) x).trans
    (c.net.preserved (c.bottom n) (c.gap m n) _ ?_)
  exact (Nat.cast_le.mpr ((pad_count _ _).trans h)).trans (c.room n)

end Machine

end Compact

end UnitaryQFT.Preprocessing.Wired
