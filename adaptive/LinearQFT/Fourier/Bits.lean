import LinearQFT.Fourier.QFT

/-! Binary coordinates. The index zero always denotes the least significant bit. -/

noncomputable section
namespace LinearQFT
open Finset

abbrev Bits (p : ℕ) := Fin p → Bool

variable {p a b : ℕ}

def bit (x : Word p) (j : ℕ) : Bool := x.val.testBit j

@[simp] theorem bit_zero (j : ℕ) : bit (0 : Word p) j = false := by simp [bit]

theorem bit_high (x : Word p) {i : ℕ} (h : p ≤ i) : bit x i = false :=
  Nat.testBit_lt_two_pow ((ZMod.val_lt x).trans_le (Nat.pow_le_pow_right (by decide) h))

theorem bit_cast (x : ℕ) {i : ℕ} (h : i < p) :
    bit (x : Word p) i = x.testBit i := by
  simp [bit, ZMod.val_natCast, Nat.testBit_mod_two_pow, h]

def bitsEquiv (p : ℕ) : Word p ≃ Bits p :=
  Equiv.ofBijective (fun x i => bit x i) <| by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro x y he
      apply ZMod.val_injective _
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < p
      · exact congrFun he ⟨i,hi⟩
      · exact (bit_high x (le_of_not_gt hi)).trans (bit_high y (le_of_not_gt hi)).symm
    · simp [Bits]

theorem bitsEquiv_apply (x : Word p) (i : Fin p) : bitsEquiv p x i = bit x i := rfl

/-- Translation by a power of two pairs the words at which a given bit is
zero with those at which it is one. Higher bits can change as well. -/
theorem bit_shift (x : Word p) (i : Fin p) :
    bit (2^i.val + x) i = !(bit x i) := by
  have he : (2^i.val + x : Word p) = ↑(2^i.val + x.val : ℕ) := by
    simp
  rw [he, bit_cast _ i.isLt, Nat.testBit_two_pow_add_eq]
  rfl

theorem half_words (i : Fin p) :
    (∑ x : Word p, if bit x i then (0 : ℝ) else 1) = 2^p / 2 := by
  let f : Word p → ℝ := fun x => if bit x i then 0 else 1
  have h : (∑ x, f (2^i.val + x)) = ∑ x, f x := Equiv.sum_comp (Equiv.addLeft (2^i.val : Word p)) f
  have hsum : ∑ x, (f (2^i.val + x) + f x) = (2:ℝ)^p := by
    have hu (x : Word p) : f (2^i.val + x) + f x = 1 := by
      simp only [f, bit_shift]
      cases bit x i <;> simp
    simp [hu]
  rw [sum_add_distrib, h] at hsum
  change ∑ x, f x = _
  linarith

/-- Concatenation, with the most significant register written first. -/
def joinWord (x : Word a) (y : Word b) : Word (a+b) :=
  ↑(x.val * 2^b + y.val : ℕ)

theorem join_lt (x : Word a) (y : Word b) :
    x.val * 2^b + y.val < 2^(a+b) := by
  rw [pow_add]
  have h := Nat.mul_le_mul_right (2^b) (show x.val + 1 ≤ 2^a from ZMod.val_lt x)
  rw [add_mul, one_mul] at h
  exact (Nat.add_lt_add_left (ZMod.val_lt y) _).trans_le h

@[simp] theorem join_val (x : Word a) (y : Word b) :
    (joinWord x y).val = x.val * 2^b + y.val := by
  rw [joinWord, ZMod.val_natCast, Nat.mod_eq_of_lt (join_lt _ _)]

theorem join_low (x : Word a) (y : Word b) : (joinWord x y).val % 2^b = y.val := by
  rw [join_val, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt y)]

theorem join_high (x : Word a) (y : Word b) : (joinWord x y).val / 2^b = x.val := by
  rw [join_val, Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (ZMod.val_lt y),
    add_zero]

def joinEquiv (a b : ℕ) : Word a × Word b ≃ Word (a+b) :=
  Equiv.ofBijective (fun z => joinWord z.1 z.2) <| by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [pow_add]⟩
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    change joinWord x y = joinWord x' y' at h
    apply Prod.ext
    · apply ZMod.val_injective _
      rw [← join_high x y, h, join_high]
    · apply ZMod.val_injective _
      rw [← join_low x y, h, join_low]

@[simp] theorem join_apply (x : Word a) (y : Word b) :
    joinEquiv a b (x,y) = joinWord x y := rfl

end LinearQFT
