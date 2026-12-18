import LinearQFT.BitCode.Binary

/-! Binary concatenation, powers of two and uniqueness of the minimal representation. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

def zeros (n : ℕ) := List.replicate n false

@[simp] theorem zeros_len (n : ℕ) : (zeros n).length = n := by simp [zeros]
theorem zeros_succ (n : ℕ) : zeros (n+1) = false :: zeros n := List.replicate_succ
theorem zeros_add (n m : ℕ) : zeros (n+m) = zeros n ++ zeros m :=
  List.replicate_add _ _ _

@[simp] theorem val_zeros (n : ℕ) : val (zeros n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeros_succ,val,ih]

theorem bits_two (n : ℕ) : bits (2^n) = n+1 := by
  rw [bits,Nat.log_pow (by decide : 1 < 2)]

theorem encode_two (n : ℕ) : encode (2^n) = zeros n ++ [true] := by
  rw [← pad_encode]
  apply pad_eq
  · simp [bits_two]
  · simp [val_append,val]

theorem split_pad (n m x y : ℕ) (hx : x < 2^n) (hy : y < 2^m) :
    pad (n+m) (x+2^n*y) = pad n x ++ pad m y := by
  apply pad_eq
  · simp
  · simp [val_append,val_pad hx,val_pad hy]

theorem top_one (s : Stack) : encode (val (s++[true])) = s++[true] := by
  have he : val (s++[true]) = val s + 2^s.length := by simp [val_append,val]
  have hl : s.length < bits (val (s++[true])) := by
    by_contra h
    have hh := (bits_fit (val (s++[true]))).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt h))
    omega
  rw [← pad_encode]
  apply pad_eq
  · have hb := bits_le (show 0 < (s++[true]).length by simp) (val_lt (s++[true]))
    simp at hb ⊢
    omega
  · rfl

theorem encode_zero : encode 0 = [false] := by
  rw [← pad_encode,bits,Nat.log_zero_right]
  rfl

theorem pad_div (n x : ℕ) (w : Stack) (h : val w = x) :
    val (w.drop n) = x / 2^n := by
  subst x
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← List.drop_drop (i := 1) (j := n),List.drop_one,val_tail,ih,Nat.div_div_eq_div_mul,
      pow_succ]

end LinearQFT.BitCode
