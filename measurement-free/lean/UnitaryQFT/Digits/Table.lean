import UnitaryQFT.Digits.Signed

/-! Pack the argument and the coefficient rows into one bit table. The first three address bits select the source, coordinate and sign. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Digits

open Calibration Calibration.Recenter BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u r a : ℕ}


abbrev Cell (p : ℕ) := Bool × Word p × Digit p
abbrev Header := Bool × Tags

structure Data where
  rows : Block
  arg : Gaussian

def header (x : Header) : Word 3 :=
  joinWord (Select.single x.1) (joinWord (Select.single x.2.1) (Select.single x.2.2))

def unpack (w : Word 3) : Header := (bit w 2,bit w 1,bit w 0)

@[simp] theorem unpacked (x : Header) : unpack (header x) = x := by
  rcases x with ⟨b,i,g⟩
  cases b <;> cases i <;> cases g <;> rfl

def payload (a b : ℕ) (x : Cell p) : Word (a+b) :=
  if x.1 then joinWord (x.2.1.val : Word a) (x.2.2.2.val : Word b)
  else x.2.2.2.val

def address (a b : ℕ) (x : Cell p) :=
  joinWord (header (x.1,x.2.2.1)) (payload a b x)

def tableBit (t : Data) (p a b : ℕ) (y : Word (3+(a+b))) : Bool :=
  let tag := unpack (Select.upper 3 (a+b) y)
  let code := Select.lower 3 (a+b) y
  if tag.1 then
    present (t.rows.rows (Select.upper a b code).val) t.rows.fractional tag.2
      (Select.lower a b code).val
  else present t.arg (2^p) tag.2 code.val

def fromBits : ℕ → (ℕ → Bool) → ℕ
  | 0,_ => 0
  | n+1,f => Nat.bit (f 0) (fromBits n (fun i => f (i+1)))

theorem fromBits_bit (f : ℕ → Bool) (hi : i < n) :
    (fromBits n f).testBit i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rw [fromBits,Nat.testBit_bit_zero]
    | succ i =>
      rw [fromBits,Nat.testBit_bit_succ]
      exact ih _ (by omega)

def bitsFor (f : Word q → Bool) : Word (2^q) :=
  ↑(fromBits (2^q) (fun i => f i))

theorem readsBits (f : Word q → Bool) (x : Word q) : bit (bitsFor f) x.val = f x := by
  rw [bitsFor,bit_cast _ (ZMod.val_lt x),fromBits_bit _ (ZMod.val_lt x)]
  simp

def intended (t : Data) (x : Cell p) :=
  if x.1 then present (t.rows.rows x.2.1.val) t.rows.fractional x.2.2.1 x.2.2.2.val
  else present t.arg (2^p) x.2.2.1 x.2.2.2.val

def covers (a b : ℕ) (x : Cell p) : Bool :=
  if x.1 then decide (x.2.1.val < 2^a) && decide (x.2.2.2.val < 2^b)
  else decide (x.2.2.2.val < 2^(a+b))

theorem table_ok (t : Data) {x : Cell p} (hr : covers a b x) :
    bit (bitsFor (tableBit t p a b)) (address a b x).val = intended t x := by
  rw [readsBits]
  simp only [tableBit,address,Select.high,Select.low,unpacked,intended,payload]
  cases hx : x.1
  · simp [covers,hx] at hr
    simp only [Bool.false_eq_true,if_false,ZMod.val_natCast,Nat.mod_eq_of_lt hr]
  · simp [covers,hx] at hr
    simp only [ite_true,Select.high,Select.low,ZMod.val_natCast,Nat.mod_eq_of_lt hr.1,Nat.mod_eq_of_lt hr.2]

end Digits

end UnitaryQFT.Preprocessing.Wired
