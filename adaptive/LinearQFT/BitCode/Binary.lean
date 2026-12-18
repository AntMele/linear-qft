import LinearQFT.BitCode.Tapes

/-! Low bits first. Empty input stacks are padded implicitly by zero. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

def val : Stack → ℕ
  | [] => 0
  | b::w => b.toNat + 2 * val w

def low (x : ℕ) := x.testBit 0

def pad : ℕ → ℕ → Stack
  | 0,_ => []
  | n+1,x => low x :: pad n (x/2)

def front (s : Stack) := s.head?.getD false

theorem low_val (x : ℕ) : (low x).toNat = x % 2 := by
  have h := digit_if x 0
  simp only [digit,pow_zero,Nat.div_one] at h
  unfold low
  rw [h]
  cases x.testBit 0 <;> rfl

theorem low_div (x : ℕ) : (low x).toNat + 2*(x/2) = x := by
  rw [low_val,Nat.mod_add_div]

@[simp] theorem pair_low (b : Bool) (x : ℕ) : low (b.toNat + 2*x) = b := by
  cases b <;> simp [low,Nat.testBit_zero]

theorem val_front (s : Stack) : low (val s) = front s := by
  cases s <;> simp [val,front,show low 0 = false by rfl]

theorem val_tail (s : Stack) : val s.tail = val s/2 := by
  cases s with
  | nil => rfl
  | cons b w => cases b <;> simp [val]; omega

theorem val_step (s : Stack) : (front s).toNat+2*val s.tail = val s := by
  rw [← val_front,val_tail,low_div]

@[simp] theorem pad_len (n x : ℕ) : (pad n x).length = n := by
  induction n generalizing x <;> simp_all [pad]

theorem pad_get (n x j : ℕ) (hj : j < (pad n x).length) :
    (pad n x)[j] = x.testBit j := by
  induction n generalizing x j with
  | zero => simp at hj
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have h : j < (pad n (x/2)).length := by simp at hj ⊢; exact hj
      simp only [pad,List.getElem_cons_succ,ih _ _ h]
      simpa only [pow_one] using (show (x / 2^1).testBit j = x.testBit (j+1) from Nat.testBit_div_two_pow x j)

theorem val_pad {x n : ℕ} (h : x < 2^n) : val (pad n x) = x := by
  induction n generalizing x with
  | zero => simp [pad,val,show x = 0 by simpa using h]
  | succ n ih =>
    rw [pow_succ] at h
    rw [pad,val,ih (by omega : x/2 < 2^n),low_div]

theorem pad_val (s : Stack) : pad s.length (val s) = s := by
  induction s with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,pad,val_front,← val_tail]
    exact congrArg (b :: ·) ih

theorem pad_eq (n x : ℕ) (s : Stack) (h : s.length = n) (hv : val s = x) :
    pad n x = s := by rw [← h, ← hv,pad_val]

theorem pad_encode (x : ℕ) : pad (bits x) x = encode x := by
  apply List.ext_getElem
  · simp
  intro i hi h
  rw [pad_get]
  simp only [encode,List.getElem_ofFn]

@[simp] theorem val_encode (x : ℕ) : val (encode x) = x := by
  rw [← pad_encode,val_pad (bits_fit _)]

theorem val_append (x y : Stack) : val (x++y) = val x + 2^x.length * val y := by
  induction x with
  | nil => simp [val]
  | cons b l ih =>
    simp only [List.cons_append,val,List.length_cons,ih,pow_succ]
    ring

theorem val_lt (s : Stack) : val s < 2^s.length := by
  induction s with
  | nil => simp [val]
  | cons b l ih =>
    rw [val,List.length_cons,pow_succ]
    cases b <;> simp <;> omega

end LinearQFT.BitCode
