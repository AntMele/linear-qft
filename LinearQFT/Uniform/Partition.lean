import LinearQFT.Scaling.Classical

/-!
Integer scheduling. A controller needs only an upper exponent d with
ε ≥ n⁻ᵈ. We use slightly larger block and batch sizes so the classical
algorithm never has to decide an exact ceiling of a real logarithm.
-/

namespace LinearQFT.Uniform
open Blocks Factory Scaling

def divide (x w : ℕ) := (x+w-1)/w

theorem divide_spec (x w : ℕ) (hw : 0 < w) :
    (divide x w - 1)*w < x ∨ x = 0 := by
  have he : divide x w * w ≤ x+w-1 := Nat.div_mul_le_self _ _
  rw [Nat.sub_mul,one_mul]
  omega

theorem divide_cover (x w : ℕ) (hw : 0 < w) : x ≤ divide x w * w := by
  have hh := Nat.mod_add_div (x+w-1) w
  have hl := Nat.mod_lt (x+w-1) hw
  rw [divide,mul_comm]
  omega

theorem divide_eq {x w : ℕ} (hw : 0 < w) : divide x w = ⌈(x:ℝ) / w⌉₊ := by
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  apply le_antisymm
  · rcases divide_spec x w hw with h|rfl
    · have hh : ((divide x w - 1:ℕ):ℝ) < (x:ℝ) / w :=
        (lt_div_iff₀ hw').mpr (by exact_mod_cast h)
      have hh' : divide x w - 1 < ⌈(x:ℝ) / w⌉₊ := by exact_mod_cast hh.trans_le (Nat.le_ceil _)
      omega
    · simp [divide,Nat.div_eq_of_lt (by omega : w-1 < w)]
  exact Nat.ceil_le.mpr <| (div_le_iff₀ hw').mpr (by exact_mod_cast divide_cover x w hw)

theorem rounds_integer (Q : ℕ) {h : ℕ} (hh : 0 < h) : rounds Q h = divide Q (2*h) :=
  (divide_eq (by omega)).symm

def partition (b n : ℕ) (hb : 0 < b) (hn : 0 < n) : Σ L, Layout b n L :=
  if h : n ≤ b then ⟨1, .last hn h⟩
  else
    let t := partition b (n-b) hb (by omega)
    ⟨t.1+1, cast (congrArg (fun r => Layout b r (t.1+1)) (Nat.add_sub_of_le (by omega : b ≤ n)))
      (Layout.more hb t.2)⟩
termination_by n

theorem partition_count (b n : ℕ) (hb : 0 < b) (hn : 0 < n) :
    (partition b n hb hn).1 = divide n b :=
  (partition b n hb hn).2.count.trans (divide_eq hb).symm

def block (d n : ℕ) := min n ((d+8)*bits n)

theorem block_pos (d : ℕ) {n : ℕ} (hn : 0 < n) : 0 < block d n :=
  lt_min hn (Nat.mul_pos (by omega) (bits_pos _))

theorem within {d n : ℕ} {ε : ℝ} (hn : 0 < n) (he : Accuracy n d ε) :
    Blocks.width n (ε/8) ≤ block d n :=
  le_min (width_le _ _) (width_bound hn he)

theorem truncated {d n L : ℕ} {ε : ℝ} (he : Accuracy n d ε) (s : Layout (block d n) n L) :
    Near s.approx (qft n) (ε/8) := by
  have hp := he.1
  obtain ⟨hl,hn,_,ht,_⟩ := s.dimensions
  refine s.error.mono ?_
  by_cases hb : block d n = n
  · rw [hb] at ht
    have hu : L = 1 := by
      by_contra e
      have hh := Nat.mul_le_mul_right n (show 1 ≤ L-1 by omega)
      omega
    simp [truncError,hu]; positivity
  · have hb' : block d n = (d+8)*bits n := min_eq_right (by unfold block at hb; omega)
    refine s.error_le.trans ?_
    rw [hb', div_le_div_iff₀ (by positivity) (by norm_num)]
    have hh := (div_le_iff₀ hp).mp (ceilingBound hn he)
    nlinarith [Real.pi_lt_four,Nat.cast_nonneg (α := ℝ) n]

end LinearQFT.Uniform
