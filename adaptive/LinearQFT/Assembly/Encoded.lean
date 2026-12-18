import LinearQFT.Assembly.Encoding

/-! A logarithmic field width suffices simultaneously for physical
addresses, all angles and feedback, on every branch. -/

noncomputable section
namespace LinearQFT.Assembly
open Blocks Circuit Factory DecodeRAM Scaling Uniform

variable {n d : ℕ} (S : Setup) (E : Decoder.Explicit S.family)

def wordFactor (S : Setup) (d : ℕ) := factor S d + bits (1 + spaceFactor S d) + 1
def fieldWidth (S : Setup) (d n : ℕ) := wordFactor S d * bits n
def outputFactor (S : Setup) (d : ℕ) := recordFactor S d * (12+4*wordFactor S d)

theorem enough (d : ℕ) (hn : 0 < n) (h2 : bits n ^ 2 ≤ n) :
    let p := 2*block d n
    p+1 ≤ fieldWidth S d n ∧ bits (n+peak (batch S d n) p) ≤ fieldWidth S d n := by
  have hs := integer_sizes S (layout d n hn)
  have he : n+peak (batch S d n) (2*block d n) ≤ (1+spaceFactor S d)*n := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_left (hs.live.trans (Nat.mul_le_mul_left _ h2)) _
  have hb := (bits_mono he).trans (bits_mul (1+spaceFactor S d) n)
  have hw := hs.width
  have := Nat.le_mul_of_pos_right (bits (1+spaceFactor S d)) (bits_pos n)
  dsimp only [fieldWidth,wordFactor]
  rw [add_mul,add_mul,one_mul]
  have := bits_one n
  omega

theorem encoded_size {t : Tape} (ht : t.length ≤ recordFactor S d*n) :
    (t.map (encode (fieldWidth S d n))).length * packetBits (fieldWidth S d n) ≤
      outputFactor S d * n * bits n := by
  rw [List.length_map]
  have hh : packetBits (fieldWidth S d n) ≤ (12+4*wordFactor S d)*bits n := by
    rw [packetBits,fieldWidth,add_mul 12, mul_assoc]
    have := bits_one n
    omega
  exact (Nat.mul_le_mul ht hh).trans (le_of_eq (by unfold outputFactor; ring))

theorem encoded_schedule (d : ℕ) (hn : 0 < n) (h2 : bits n ^ 2 ≤ n) (h3 : bits n ^ 3 ≤ n) :
    let U := pool (2*block d n) (rowCount S d n)
    let X := word data n
    let W := fieldWidth S d n
    U.Finite ∧ U.ncard ≤ spaceFactor S d * bits n^2 ∧
    ∃ t, Exec U U X X (channel S d n hn) t ∧
      ∀ o, t o ∈ instructions S E d n hn ∧ Fits (U ∪ Set.range X) (t o) ∧
        Budget (2*block d n+1) (recordFactor S d*n) (t o) ∧
        ((t o).map (encode W)).map Packet.decode = t o ∧
        ((t o).map (encode W)).length * packetBits W ≤ outputFactor S d*n*bits n := by
  obtain ⟨t,ht,hu⟩ := assembled (d := d) S E hn h2 h3
  have hs := integer_sizes S (layout d n hn)
  have hk := enough S d hn h2
  refine ⟨pool_finite _ _,(pool_bound _ _ hs.positive).trans hs.live,t,ht,?_⟩
  intro o
  obtain ⟨hi,hf,hb⟩ := hu o
  refine ⟨hi,hf,hb,?_,encoded_size S hb.length⟩
  exact encoding_roundtrip (fun _ hw => short_address hs.positive hw) hk.2 hf
    (fun g hg => (hb.precision g hg).trans hk.1)

end LinearQFT.Assembly
