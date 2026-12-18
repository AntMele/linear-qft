import LinearQFT.Classical.Correction

/-!
Static costs computed from the actual program. We charge for both sides
of every branch and every iteration of the worklist loop. Constants here
are upper bounds for this particular implementation.
-/

namespace LinearQFT.DecodeRAM
open Decoder Factory RAM

variable {h p d D : ℕ}

def inner (d D : ℕ) := 1022 + 58*D + 211*D*d + 46*D*d^2 + 18*D^2*d^2 + 230*d

theorem stream_ops (h p d D : ℕ) :
    stream.ops (shape (4*h) h p d D) = 25 + 65*h + 103*p + inner d D*h*p := by
  simp only [stream, initStream, advance, newSyndrome, writeBits, updateCarry, nextBit,
    needed, exclusive, hits, binary, initStack, zeroGuess, pop, votes, flipBit, toggle,
    changeChecks, pushAdjacent, Cmd.tab, Cmd.ops, Expr.ops, size_eq, size, budget, inner]
  ring

theorem decoder_ops (h p d D : ℕ) :
    decoder.ops (shape (4*h) h p d D) =
      81 + 156*h + 273*p + (2*inner d D + 234)*h*p := by
  simp only [decoder, Cmd.ops, stream_ops, subtractWords, borrowBit, measured, owed, difference,
    save, Cmd.tab, Expr.ops, size_eq, size]
  ring

theorem stream_le_decoder (h p d D : ℕ) :
    stream.ops (shape (4*h) h p d D) ≤ decoder.ops (shape (4*h) h p d D) := by
  rw [decoder,Cmd.ops,Cmd.ops]
  omega

def capFactor (d D : ℕ) := limit 4 1 1 d D

theorem cap_bound (hh : 0 < h) (hp : 0 < p) :
    (shape (4*h) h p d D).cap ≤ capFactor d D * (4*h*p + 2) := by
  have ha : h ≤ 4*h*p + 2 := by nlinarith
  have hb : p ≤ 4*h*p + 2 := by nlinarith
  let L := 4*h*p + 2
  have hl : 1 ≤ L := by unfold L; omega
  calc
    _ ≤ limit (4*L) L L d D := by
      simp only [cap_eq, limit, budget]
      gcongr
    _ ≤ capFactor d D * L := by
      unfold limit capFactor budget
      simp only [limit,budget]
      nlinarith [Nat.mul_le_mul_left (2*d+2*D+d*D+8) hl]

theorem length_bound (hh : 0 < h) (hp : 0 < p) :
    bits (shape (4*h) h p d D).cap ≤ (bits (capFactor d D)+1) * bits (4*h*p + 2) := by
  refine (bits_mono (cap_bound hh hp)).trans ((bits_mul _ _).trans ?_)
  rw [add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (bits_pos _)) _

def localFactor (d D : ℕ) := 744 + 2*inner d D

theorem decoder_local (hh : 0 < h) (hp : 0 < p) :
    decoder.ops (shape (4*h) h p d D) ≤ localFactor d D * (h*p) := by
  rw [decoder_ops,localFactor]
  nlinarith [Nat.mul_le_mul_left h hp, Nat.mul_le_mul_right p hh]

def decoderFactor (d D : ℕ) := localFactor d D * (64 * (bits (capFactor d D)+1))

theorem decoder_time (hh : 0 < h) (hp : 0 < p) :
    decoder.bitOps (shape (4*h) h p d D) ≤ decoderFactor d D * (4*h*p) * bits (4*h*p+2) := by
  refine (Nat.mul_le_mul (decoder_local (d := d) (D := D) hh hp)
    (Nat.mul_le_mul_left 64 (length_bound hh hp))).trans ?_
  unfold decoderFactor
  rw [show 4*h*p = 4*(h*p) by ring]
  nlinarith only [show 0 ≤ localFactor d D * (h*p) * (64 * ((bits (capFactor d D)+1) *
    bits (4*(h*p)+2))) by positivity]

theorem stream_time (hh : 0 < h) (hp : 0 < p) :
    stream.bitOps (shape (4*h) h p d D) ≤ decoderFactor d D * (4*h*p) * bits (4*h*p+2) :=
  (Nat.mul_le_mul_right _ (stream_le_decoder h p d D)).trans (decoder_time hh hp)

/-- Recovery, with the same program and budget on every input. -/
theorem recovery_with_cost (C : Decoder.Code h) (hh : 0 < h) (hp : 0 < p)
    {z : Fin (4*h) → Word p}
    (hs : ∀ k : Fin p, ((Resource.layer z k).card : ℝ) ≤ C.τ * (4*h : ℕ))
    {a : Mem} (ht : Tables C.graph a) (hv : Words (a .syndrome) (C.graph.sums z)) (l : Env) :
    let s := shape (4*h) h p C.d C.D
    Words (stream.exec s l a .labels) z ∧
      stream.bitOps s ≤ decoderFactor C.d C.D * (4*h*p) * bits (4*h*p+2) := by
  have hm := (stream_spec ht C.regular C.bounded hv l).2
  change Words _ (C.dec (C.graph.sums z)) at hm
  rw [C.recover hs] at hm
  exact ⟨hm,stream_time hh hp⟩

theorem estimate_with_cost (C : Decoder.Code h) (hh : 0 < h) (hp : 0 < p)
    (o : Checks p h) {a : Mem} (ht : Tables C.graph a) (ho : Inputs a o) (l : Env) :
    let s := shape (4*h) h p C.d C.D
    Answers (decoder.exec s l a) (estimate C o) ∧
      decoder.bitOps s ≤ decoderFactor C.d C.D * (4*h*p) * bits (4*h*p+2) :=
  ⟨decoder_spec C o ht ho l, decoder_time hh hp⟩

end LinearQFT.DecodeRAM
