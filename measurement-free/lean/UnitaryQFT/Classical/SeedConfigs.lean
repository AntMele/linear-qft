import LinearQFT.Fourier.Bits

/-! Enumerate all computational basis states in increasing binary order,
with the least significant bit on wire zero. -/
namespace UnitaryQFT.Preprocessing
open LinearQFT
variable {n : ℕ}

def asBits (i : Fin (2^n)) : Fin n → Bool := fun j => i.val.testBit j.val

def configs (n : ℕ) : List (Fin n → Bool) := (List.finRange (2^n)).map asBits

theorem asBits_injective (n : ℕ) : Function.Injective (asBits (n:=n)) := by
  intro i j h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · exact congrFun h ⟨k,hk⟩
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hk)
  exact (Nat.testBit_lt_two_pow (i.isLt.trans_le hp)).trans
    (Nat.testBit_lt_two_pow (j.isLt.trans_le hp)).symm

theorem configs_nodup (n : ℕ) : (configs n).Nodup :=
  (List.nodup_finRange _).map (asBits_injective n)

@[simp] theorem mem_configs (x : Fin n → Bool) : x ∈ configs n := by
  obtain ⟨y,rfl⟩ := (bitsEquiv n).surjective x
  exact List.mem_map.mpr ⟨⟨y.val,y.val_lt⟩,List.mem_finRange _,rfl⟩

@[simp] theorem configs_length (n : ℕ) : (configs n).length = 2^n := by
  simp [configs]

end UnitaryQFT.Preprocessing
