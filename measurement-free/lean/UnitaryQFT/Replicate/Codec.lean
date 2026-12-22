import UnitaryQFT.Select.Split

/-! A computable encoding with one wire per bit. Combining two fields uses the low bits for the right field. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Replicate

open BitPlans BitPlans.Code Compact
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {m n b a d i k p w g : ℕ}


structure Codec (A : Type) [Reg A] (a : ℕ) where
  pins : Pos A ≃ Fin a
  enc : A → Word a
  dec : Word a → A
  left : ∀ x, dec (enc x) = x
  bits : ∀ x i, bit (enc x) (pins i).val = atBit x i

namespace Codec
variable (e : Codec A a) (l : Codec B b)

omit [Fintype A] [DecidableEq A] in
theorem eq (x : A) : e.enc x = word e.pins x := by
  apply (bitsEquiv a).injective
  funext j
  obtain ⟨i,rfl⟩ := e.pins.surjective j
  rw [bitsEquiv_apply,bitsEquiv_apply,word_read,Equiv.symm_apply_apply,e.bits]

omit [Fintype A] [DecidableEq A] in
theorem right (y : Word a) : e.enc (e.dec y) = y := by
  obtain ⟨x,rfl⟩ := (word e.pins).surjective y
  rw [←e.eq,e.left]

omit [Fintype A] [DecidableEq A] in
theorem unpack (y : Word a) (i : Pos A) :
    atBit (e.dec y) i = bit y (e.pins i).val := by rw [←e.bits,e.right]

def plain (n : ℕ) : Codec (Word n) n :=
  ⟨wordOrder _,id,id,fun _ => rfl,fun _ _ => rfl⟩

def prod : Codec (A × B) (a+b) where
  pins := (Equiv.sumCongr e.pins l.pins).trans ((Equiv.sumComm _ _).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_comm b a))))
  enc x := joinWord (e.enc x.1) (l.enc x.2)
  dec y := (e.dec (Select.upper a b y),l.dec (Select.lower a b y))
  left := by intro x; simp [e.left,l.left]
  bits := by
    rintro ⟨x,y⟩ (i|i)
    · change (joinWord (e.enc x) (l.enc y)).val.testBit (b+(e.pins i).val) = atBit x i
      rw [←e.bits,bit,←join_high (e.enc x) (l.enc y),Nat.testBit_div_two_pow]
      congr 1
      omega
    · change (joinWord (e.enc x) (l.enc y)).val.testBit (l.pins i).val = atBit y i
      rw [←l.bits,bit,←join_low (e.enc x) (l.enc y),Nat.testBit_mod_two_pow]
      simp [(l.pins i).isLt]

end Codec

end Replicate

end UnitaryQFT.Preprocessing.Wired
