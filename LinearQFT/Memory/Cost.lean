import LinearQFT.Memory.Space

/-!
The space and time bounds for processing both modular syndromes.
The occupied banks are reused at the next bit position.
-/

namespace LinearQFT.Compact
open Decoder DecodeRAM RAM

variable {h d D p : ℕ}

theorem scratch_bound (hh : 0 < h) :
    scratchWords h d D ≤ scratchWords 1 d D * h := by
  have he : scratchWords h d D + scratchWords 0 d D*h =
      scratchWords 1 d D*h + scratchWords 0 d D := by
    unfold scratchWords unitShape
    simp only [cap_eq,limit,budget]
    ring
  have hh' := Nat.le_mul_of_pos_right (scratchWords 0 d D) hh
  omega

theorem bits_self (n : ℕ) : bits n ≤ n+1 := Nat.add_le_add_right (Nat.log_le_self _ _) _

theorem registers_bound (hh : 0 < h) (hp : 0 < p) :
    bits (shape (4*h) h p d D).cap ≤ (6*capFactor d D + 1)*(h*p) := by
  refine (bits_self _).trans ((Nat.add_le_add_right (cap_bound (d := d) (D := D) hh hp) 1).trans ?_)
  have hh' := Nat.mul_pos hh hp
  nlinarith [Nat.le_mul_of_pos_right (capFactor d D) hh']

def memFactor (d D : ℕ) :=
  scratchWords 1 d D * (bits (capFactor d D)+1) + 14 + 128*(6*capFactor d D+1)

theorem space_bound (hh : 0 < h) (hp : 0 < p) :
    space h p d D ≤ memFactor d D * (h*p + h*bits (4*h+2)) := by
  have hl := length_bound (d := d) (D := D) hh (le_refl 1)
  rw [mul_one] at hl
  have hs := Nat.mul_le_mul (scratch_bound (d := d) (D := D) hh) hl
  have hr := Nat.mul_le_mul_left 128 (registers_bound (d := d) (D := D) hh hp)
  unfold space unitShape memFactor
  refine (Nat.add_le_add (Nat.add_le_add_right hs (14*h*p)) hr).trans ?_
  rw [show scratchWords 1 d D*h*((bits (capFactor d D)+1)*bits (4*h+2)) =
     scratchWords 1 d D*(bits (capFactor d D)+1)*(h*bits (4*h+2)) by ring]
  nlinarith only [Nat.zero_le (scratchWords 1 d D*(bits (capFactor d D)+1)*(h*p)),
    Nat.zero_le ((14+128*(6*capFactor d D+1))*(h*bits (4*h+2)))]

/-- Every column is processed twice. The linear term allows for arithmetic
on the four measurement arrays, packing and copying the buffers. -/
def work (h p d D : ℕ) :=
  2*p*advance.ops (unitShape h d D) + 200*h*p + 64*(h+p+1)

theorem pass_ops (h d D : ℕ) :
    advance.ops (unitShape h d D) = 99 + inner d D*h := by
  have he := stream_ops h 1 d D
  simp only [stream,initStream,Cmd.tab,Cmd.ops,Expr.ops,size_eq,size] at he
  unfold unitShape
  omega

theorem work_bound (h p d D : ℕ) :
    work h p d D ≤ decoder.ops (shape (4*h) h p d D) := by
  rw [work,pass_ops,decoder_ops]
  nlinarith [Nat.zero_le (h*p)]

theorem time_bound (hh : 0 < h) (hp : 0 < p) :
    work h p d D * (64 * bits (shape (4*h) h p d D).cap) ≤
      decoderFactor d D * (4*h*p) * bits (4*h*p+2) :=
  (Nat.mul_le_mul_right _ (work_bound h p d D)).trans (decoder_time hh hp)

end LinearQFT.Compact
