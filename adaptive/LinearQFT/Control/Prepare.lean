import LinearQFT.Control.Cost

/-!
The controller starts with the input length, a fixed number of integer
constants and the two graph machines. In particular it need not compute
a real logarithm of the requested accuracy. This file handles the
integer divisions and the five parameter words.
-/

namespace LinearQFT.Control
open Uniform Blocks DecodeRAM

def countUp (w : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,x => if x = 0 then 0 else countUp w k (x-w)+1

theorem divide_step {x w : ℕ} (hw : 0 < w) (hx : 0 < x) :
    divide x w = divide (x-w) w + 1 := by
  by_cases h : x ≤ w
  · have h1 : divide x w ≤ 1 := by
      have hh : divide x w*w ≤ x+w-1 := Nat.div_mul_le_self _ _
      by_contra hn
      have hh' : 2*w ≤ divide x w * w := Nat.mul_le_mul_right _ (by omega)
      omega
    have h2 := divide_cover x w hw
    have h3 : divide x w ≠ 0 := by intro e; rw [e,zero_mul] at h2; omega
    rw [Nat.sub_eq_zero_of_le h,show divide 0 w = 0 by
      simp [divide,Nat.div_eq_of_lt (by omega : w-1 < w)]]
    omega
  · unfold divide
    rw [show x+w-1 = (x-w+w-1)+w by omega,Nat.add_div_right _ hw]

theorem countUp_eq {x w k : ℕ} (hw : 0 < w) (hx : x ≤ k) :
    countUp w k x = divide x w := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by omega
    simp [countUp,this,divide,Nat.div_eq_of_lt (by omega : w-1 < w)]
  | succ k ih =>
    rw [countUp]
    split
    · next hz => simp [hz,divide,Nat.div_eq_of_lt (by omega : w-1 < w)]
    · next hz => rw [divide_step hw (Nat.pos_of_ne_zero hz),ih (by omega)]

theorem divide_le (x : ℕ) {w : ℕ} (hw : 0 < w) : divide x w ≤ x := by
  rcases divide_spec x w hw with h | h
  · have := Nat.le_mul_of_pos_right (divide x w - 1) hw
    omega
  · simp [h,divide,Nat.div_eq_of_lt (by omega : w-1 < w)]

def initial (W : ℕ) (u : Mem) (n b h L B : ℕ) : State :=
  ⟨W,u,fun i => unitRow (match i with
    | 0 => n | 1 => b | 2 => h | 3 => L | 4 => B | _ => 0)⟩

def prepare (W : ℕ) (u : Mem) (n b h : ℕ) : State :=
  let L := countUp b n n
  let Q := copies L
  initial W u n b h L (countUp (2*h) Q Q)

theorem prepare_eq (W : ℕ) (u : Mem) (n b h : ℕ) (hb : 0 < b) (hh : 0 < h) :
    prepare W u n b h =
      initial W u n b h (divide n b) (divide (copies (divide n b)) (2*h)) := by
  simp only [prepare,countUp_eq hb le_rfl,countUp_eq (show 0 < 2*h by omega) le_rfl]

theorem initial_fits {W n b h L B : ℕ} {u : Mem}
    (hn : bits n ≤ W) (hb : b ≤ n) (hh : bits h ≤ W) (hl : L ≤ n) (hB : B ≤ 2*n) :
    (initial W u n b h L B).Fits 2 := by
  have hw : bits (2*n) ≤ 2*(W+1) := by
    have he := bits_add n n
    rw [two_mul]
    omega
  have he (v : ℕ) (hv : v ≤ 2*n ∨ v = h) (j : ℕ) : bits (unitRow v j) ≤ 2*(W+1) := by
    have hu : unitRow v j ≤ v := by rw [unitRow]; split <;> omega
    apply (bits_mono hu).trans
    rcases hv with hf|rfl
    · exact (bits_mono hf).trans hw
    · omega
  intro i j
  simp only [initial]
  apply he
  split <;> omega

end LinearQFT.Control
