import LinearQFT.Circuit.Controlled

/-! Splitting off the low bit and passing the carry to the high bits. -/

noncomputable section
namespace LinearQFT.Circuit
open Resource

def oneBit : Word 1 ≃ Bool := (bitsEquiv 1).trans (Equiv.funUnique _ _)

theorem oneBit_wire : Wiring oneBit := fun _ => ⟨(0 : Fin 1), fun _ => rfl⟩

@[simp] theorem oneBit_value (b : Bool) : (oneBit.symm b).val = b.toNat := by
  have H := oneBit.apply_symm_apply b
  change (oneBit.symm b).val.testBit 0 = b at H
  rw [Nat.testBit_zero] at H
  have hu := ZMod.val_lt (oneBit.symm b)
  norm_num at hu
  rw [Nat.mod_eq_of_lt hu] at H
  generalize (oneBit.symm b).val = n at hu H ⊢
  cases b <;> simp at H ⊢ <;> omega

/-- Concatenate a word with a single low bit. -/
def pack (p : ℕ) : Word p × Bool ≃ Word (p+1) :=
  (Equiv.prodCongr (Equiv.refl _) oneBit.symm).trans (joinEquiv p 1)

theorem pack_wire (p : ℕ) : Wiring (pack p) :=
  ((Wiring.refl _).prod oneBit_wire.symm).trans (Wiring.join p 1)

variable {p : ℕ}

@[simp] theorem pack_value (x : Word p) (b : Bool) :
    (pack p (x,b)).val = x.val * 2 + b.toNat := by
  simp [pack]

def carryBit (a b c : Bool) : Bool := a ^^ ((b ^^ a) && (c ^^ a))

def lowSum (a b c : Bool) : Bool := (b ^^ a) ^^ c

theorem full_adder (a b c : Bool) :
    a.toNat + b.toNat + c.toNat = (carryBit a b c).toNat * 2 + (lowSum a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

def withCarry (x y : Word p) (c : Bool) : Word p := ↑(x.val + y.val + c.toNat : ℕ)

theorem pack_cast (x : Word p) (b : Bool) :
    pack p (x,b) = ↑(x.val * 2 + b.toNat : ℕ) := by
  rw [← pack_value, ZMod.natCast_zmod_val]

theorem pack_add (x y : Word p) (a b c : Bool) :
    pack p (withCarry x y (carryBit a b c), lowSum a b c) =
      withCarry (pack p (x,a)) (pack p (y,b)) c := by
  rw [pack_cast, withCarry, withCarry, pack_value, pack_value, ZMod.val_natCast,
    ZMod.natCast_eq_natCast_iff, pow_succ]
  rw [show x.val * 2 + a.toNat + (y.val * 2 + b.toNat) + c.toNat =
      (x.val + y.val + (carryBit a b c).toNat) * 2 + (lowSum a b c).toNat by
    have := full_adder a b c
    omega]
  exact ((Nat.mod_modEq _ _).mul_right' 2).add_right _

/-- A carry is a spectator at both ends of a recursive call. -/
def carryAdd (z : Pair p × Bool) : Pair p × Bool :=
  ((z.1.1, withCarry z.1.1 z.1.2 z.2),z.2)

theorem carryAdd_false (z : Pair p) :
    carryAdd (z,false) = ((z.1,z.2+z.1),false) := by
  simp [carryAdd, withCarry, add_comm]

end LinearQFT.Circuit
