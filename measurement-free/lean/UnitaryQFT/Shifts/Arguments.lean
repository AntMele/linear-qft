import UnitaryQFT.Shifts.Pull
import UnitaryQFT.Fourier.Packing
import UnitaryQFT.Phases.Product

/-!
Pack both retained products with a common second argument into one
product of width 2q. The inputs to this batch are projections of the
original bits, including the zero padding.
-/

noncomputable section
namespace UnitaryQFT.Shifts
open LinearQFT LinearQFT.Circuit Matrix Finset

abbrev Args (q r : ℕ) := Batch.Input (Fin r) (2*q)

theorem args_width (q r : ℕ) : width (Args q r) = 4*(q*r) := by
  simp only [Args, Batch.Input, width_prod, width_array, width_word, Fintype.card_fin]
  ring

variable {q r : ℕ}

/-- The high half of a word, with the low bits cleared. -/
def clearLow (x : Word q) : Word q := ((x.val / 2^(q/2) * 2^(q/2) : ℕ) : Word q)

theorem clearLow_val (x : Word q) :
    (clearLow x).val = x.val / 2^(q/2) * 2^(q/2) := by
  rw [clearLow, ZMod.val_natCast, Nat.mod_eq_of_lt
    (lt_of_le_of_lt (Nat.div_mul_le_self x.val _) (ZMod.val_lt x))]

theorem clearLow_proj (q : ℕ) : Projection (clearLow (q := q)) := by
  intro i
  change Fin q at i
  by_cases h : q/2 ≤ i.val
  · right
    refine ⟨i, fun x => ?_⟩
    change (clearLow x).val.testBit i.val = x.val.testBit i.val
    rw [clearLow_val, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow,
      Nat.sub_add_cancel h]
    simp [h]
  · left
    refine ⟨false, fun x => ?_⟩
    change (clearLow x).val.testBit i.val = false
    rw [clearLow_val, Nat.testBit_mul_two_pow]
    simp [h]

theorem part_proj (q P i : ℕ) : Projection (fun x : Word P => part q x.val i) := by
  intro j
  change Fin q at j
  have he (x : Word P) : atBit (part q x.val i) j = bit x (j.val + q*i) := by
    change (part q x.val i).val.testBit j.val = x.val.testBit (j.val + q*i)
    rw [part_val, wordDigit, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp [j.isLt]
  by_cases h : j.val + q*i < P
  · exact .inr ⟨(⟨_,h⟩ : Fin P), fun x => he x⟩
  · exact .inl ⟨false, fun x => (he x).trans (bit_high _ (by omega))⟩

private theorem join_proj {A B C : Type} [Reg A] [Reg B] [Reg C]
    {f : A → B} {g : A → C} (hf : Projection f) (hg : Projection g) :
    Projection (fun x => (f x,g x)) := by
  rintro (i|i)
  · exact hf i
  · exact hg i

private theorem proj_of_wire {A B : Type} [Reg A] [Reg B] {e : A ≃ B}
    (h : Wiring e) : Projection e := fun i => .inr (h i)

/-- The last output word has no adjacent product. -/
def neighbor (q r j : ℕ) (x : Word (q*r)) : Word q :=
  if j+1 < r then part q x.val (r-1-(j+1)) else 0

def firstArg (q r j : ℕ) (x : Word (q*r)) : Word (2*q) :=
  castWord (two_mul q).symm
    (joinEquiv q q (part q x.val (r-1-j), clearLow (neighbor q r j x)))

def secondArg (q r j : ℕ) (y : Word (q*r)) : Word (2*q) :=
  ((part q y.val j).val : Word (2*q))

def arguments (q r : ℕ) (z : Word (q*r) × Word (q*r)) : Args q r :=
  (fun j => firstArg q r j.val z.1, fun j => secondArg q r j.val z.2)

theorem firstArg_proj (q r j : ℕ) : Projection (firstArg q r j) := by
  have hn : Projection (neighbor q r j) := by
    unfold neighbor
    by_cases h : j+1 < r
    · simpa only [if_pos h] using part_proj q (q*r) (r-1-(j+1))
    · simpa only [if_neg h] using
        (Projection.const (A := Word (q*r)) (0 : Word q))
  exact (proj_of_wire (Wiring.cast (two_mul q).symm)).comp
    ((proj_of_wire (Wiring.join q q)).comp
      (join_proj (part_proj q (q*r) (r-1-j)) ((clearLow_proj q).comp hn)))

theorem secondArg_proj (q r j : ℕ) : Projection (secondArg q r j) :=
  (Projection.widen q (2*q)).comp (part_proj q (q*r) j)

theorem arguments_proj (q r : ℕ) : Projection (arguments q r) := by
  rintro (⟨j,i⟩|⟨j,i⟩)
  · exact ((firstArg_proj q r j.val).comp Projection.fst) i
  · exact ((secondArg_proj q r j.val).comp Projection.snd) i

end UnitaryQFT.Shifts
