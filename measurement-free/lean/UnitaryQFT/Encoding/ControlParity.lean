import UnitaryQFT.Encoding.SelectorAverage
import UnitaryQFT.Encoding.ExpandBatch
import UnitaryQFT.Encoding.RowBitsCore

/-! A parity circuit for the signs in the tolerant projection. -/
noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
variable {X J K : Type} [Reg X] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  {c d j : ℕ}

theorem bit_xor {f g : X → Bool} (hf : Computes f c) (hg : Computes g d) :
    Computes (fun x => f x ^^ g x) (c+d+5) := by
  apply (hf.pair hg).seq (g := fun z : Bool × Bool => z.1 ^^ z.2)
  apply Computes.toggle 2
  intro M _ _ _ p hp
  have ha := bit_control (P:=3) (f:=fun x => (p x).1) (hp (.inl ()))
  have hb := bit_control (P:=3) (f:=fun x => (p x).2) (hp (.inr ()))
  apply ((ha.seq hb).mono le_rfl (by decide : max 0 0 ≤ 2)).change
  rintro ⟨x,b⟩
  simp

theorem sign_xor (u v : Bool) : sign (u ^^ v) = sign u * sign v := by
  cases u <;> cases v <;> simp [sign]

theorem sign_inj : Function.Injective sign := by
  rintro (_|_) (_|_) <;> norm_num [sign]

theorem parity_compute {f : X → K → Bool} (hf : ∀ i, Computes (fun x => f x i) c) :
    ∃ b, Computes b (Fintype.card K*(c+5)) ∧ ∀ x, sign (b x) = ∏ i, sign (f x i) := by
  have aux (S : Finset K) :
      ∃ b, Computes b (S.card*(c+5)) ∧ ∀ x, sign (b x) = ∏ i ∈ S, sign (f x i) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => false, by simpa using Computes.proj (Projection.const (A := X) false), by simp [sign]⟩
    | @insert i S hi ih =>
      obtain ⟨b,hb,he⟩ := ih
      rw [card_insert_of_notMem hi,Nat.succ_mul,← add_assoc]
      exact ⟨_,bit_xor hb (hf i),fun x => by rw [sign_xor,he,prod_insert hi,mul_comm]⟩
  simpa using aux univ

theorem factor_bit (a : ℤ) (z : Word (j+1)) :
    factor ((2:ℤ)^j*a) z = sign (decide (¬(2:ℤ) ∣ a) && bit z 0) := by
  rw [factor_sign]
  let w := (-(a:Word (j+1)))*z
  have he : (w.val % 2 = 0) ↔ (2:ℤ) ∣ a ∨ z.val % 2 = 0 := by
    have hh : (w.val:ℤ) ≡ -a*z.val [ZMOD (2:ℤ)^(j+1)] := by
      rw [Int.modEq_iff_dvd]
      have hu := ZMod.intCast_zmod_eq_zero_iff_dvd (-a*z.val-w.val) (2^(j+1))
      push_cast at hu
      exact hu.mp (by simp [w])
    have hv := hh.of_dvd (show (2:ℤ) ∣ (2:ℤ)^(j+1) by simp [pow_succ])
    rw [Int.ModEq, Int.mul_emod] at hv
    rcases (show -a % 2 = 0 ∨ -a % 2 = 1 by omega) with h|h <;> rw [h] at hv <;> simp only [zero_mul,one_mul,Int.zero_emod,Int.emod_emod] at hv <;> omega
  change (if w.val % 2 = 0 then (1:ℂ) else -1) = _
  rw [if_congr he rfl rfl,bit,Nat.testBit_zero]
  split_ifs <;> simp [sign] <;> intros <;> omega

omit [Fintype K] [DecidableEq K] in
theorem plane_mul (E : Matrix K J ℤ) (S : Finset J) (i : K) :
    (E *ᵥ plane j S) i = 2^j*(E *ᵥ plane 0 S) i := by
  simp only [mulVec,dotProduct,mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ S <;> simp [plane,hx,mul_comm]

end UnitaryQFT.Encoding.Sparse
