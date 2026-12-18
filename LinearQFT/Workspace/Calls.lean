import LinearQFT.Workspace.Encoding

/-!
The maximum over all syntactic decoder calls is charged once. Even nested
feedback blocks need only the packed result of a previous call.
-/

namespace LinearQFT.Control
open Compact DecodeRAM

variable {h p d D w : ℕ}

theorem wider (hh : h ≤ w) (hp : p ≤ w) : space h p d D ≤ space w w d D := by
  unfold space scratchWords unitShape
  simp only [cap_eq,limit,Decoder.budget]
  gcongr <;> apply bits_mono <;> gcongr

def Script.calls (d D : ℕ) : Script → Prop
  | .basic _ => False
  | .seq x y | .test _ x y => x.calls d D ∨ y.calls d D
  | .loop _ x | .sense _ x | .product _ _ x => x.calls d D
  | .decode _ _ e E x => d = e ∧ D = E ∨ x.calls d D

def Script.bankFactor : Script → ℕ
  | .basic _ => 0
  | .seq x y | .test _ x y => max x.bankFactor y.bankFactor
  | .loop _ x | .sense _ x | .product _ _ x => x.bankFactor
  | .decode _ _ d D x => max (8 * memFactor d D) x.bankFactor

theorem Script.factors {x : Script} (h : x.calls d D) : 8*memFactor d D ≤ x.bankFactor := by
  induction x with
  | basic => contradiction
  | seq _ _ h₁ h₂ | test _ _ _ h₁ h₂ =>
    rcases h with h | h
    · exact le_max_of_le_left (h₁ h)
    · exact le_max_of_le_right (h₂ h)
  | loop _ _ ih | sense _ _ ih | product _ _ _ ih => exact ih h
  | decode _ _ _ _ _ ih =>
    rcases h with ⟨rfl,rfl⟩ | h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h)

set_option synthInstance.maxSize 512 in
theorem Script.decoder_storage {x : Script} (hc : x.calls d D) (hh : h ≤ w) (hp : p ≤ w) :
    Stores (Storage h p d D) (x.bankFactor*(w+1)^2) := by
  apply stores_more (storage_bits h p d D)
  refine (wider (hh.trans (Nat.le_succ w)) (hp.trans (Nat.le_succ w))).trans ?_
  refine (space_bound (Nat.succ_pos w) (Nat.succ_pos w)).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ (factors hc))
  rw [mul_comm 8, mul_assoc]
  apply Nat.mul_le_mul_left
  have he := Nat.mul_le_mul_left (w+1) (Compact.bits_self (4*(w+1)+2))
  nlinarith

/-- Count a register for every scalar in the fixed expressions, even
when mutually exclusive branches would allow them to share a register. -/
def Kernel.registers : Kernel → ℕ
  | .skip => 1
  | .emit op => op.weight+8
  | .seq x y => x.registers+y.registers+1
  | .test v x y => v.weight+x.registers+y.registers+1
  | .forEach n _ a => n.weight+a.registers+4

def Script.registers : Script → ℕ
  | .basic k => k.registers
  | .seq a b => a.registers+b.registers+1
  | .test v a b => v.weight+a.registers+b.registers+1
  | .loop n b => n.weight+b.registers+4
  | .product a b k => a.weight+b.weight+k.registers+8
  | .sense q k => q.weight+k.registers+16
  | .decode p h _ _ k => p.weight+h.weight+k.registers+8

end LinearQFT.Control
