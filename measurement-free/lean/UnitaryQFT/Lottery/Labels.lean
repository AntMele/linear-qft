import UnitaryQFT.Lottery.Distribution

/-! Each selected row specifies one linear term or a triple of factors. A missing factor uses the short circuit and requests no samples. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Lottery

open Compact Sampling Strips Digits
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


abbrev Tr (A : Type) := A × A × A
abbrev Degree (k : ℕ) := Word (k+1)
abbrev Ticket (k : ℕ) := Option (Degree k)
abbrev Active (k : ℕ) := Degree k ⊕ Tr (Ticket k)
abbrev Label (k : ℕ) := Option (Active k)
abbrev Form (m k : ℕ) := Fin m → Label k
abbrev Cell (k : ℕ) := Bool × Degree k
abbrev Bits (k : ℕ) := Bool × Tr (Cell k)
abbrev Draws (m k : ℕ) := Fin m → Bits k

def bits (k : ℕ) := 1+3*(k+2)

def put : Ticket k → Cell k
  | none => (false,0)
  | some x => (true,x)

def get (z : Cell k) : Ticket k := if z.1 then some z.2 else none

def encode : Active k → Bits k
  | .inl x => (false,(true,x),(false,0),false,0)
  | .inr u => (true,put u.1,put u.2.1,put u.2.2)

def decode (z : Bits k) : Active k :=
  if z.1 then .inr (get z.2.1,get z.2.2.1,get z.2.2.2) else .inl z.2.1.2

@[simp] theorem get_put (x : Ticket k) : get (put x) = x := by cases x <;> rfl

@[simp] theorem inverse (x : Active k) : decode (encode x) = x := by
  cases x <;> simp [encode,decode]

def read (b : Bool) (x : Bits k) : Label k := if b then some (decode x) else none

def keep (b : Bool) (x : Bits k) : Bool := if b then decide (encode (decode x) = x) else true

def decodeAll (x : Marks m) (z : Draws m k) : Form m k := fun i => read (x i) (z i)
def accept (x : Marks m) (z : Draws m k) : Bool := @decide (∀ i, keep (x i) (z i) = true) Fintype.decidableForallFintype
def chosen (y : Form m k) : Marks m := fun i => (y i).isSome
def fee (w : ℕ) (y : Form m k) :=
  bits k * Gaps.pop (chosen y) + w * (Gaps.pop (chosen y) + 1)

theorem card (k : ℕ) : Fintype.card (Bits k) = 2^(bits k) := by
  simp only [Bits,Tr,Cell,Degree,Word,Fintype.card_prod,Fintype.card_bool,ZMod.card,bits]
  rw [show 1+3*(k+2) = 1+((1+(k+1))+((1+(k+1))+(1+(k+1)))) by omega]
  simp only [pow_add,pow_one]

theorem single (v : Bool) (y : Label k) :
    probability (read v) (keep v) y =
      if v = y.isSome then 1 / 2^(if v then bits k else 0) else 0 := by
  cases v with
  | false => cases y <;> simp [probability,read,keep,avg_constant]
  | true =>
    cases y with
    | none => simp [probability,read,keep,avg_constant]
    | some x =>
      have he := uniform (encode (k:=k)) decode inverse x
      rw [card,Nat.cast_pow,Nat.cast_ofNat] at he
      simpa [probability,read,keep] using he

theorem all (v : Marks m) (y : Form m k) :
    probability (decodeAll v) (accept v) y =
      if v = chosen y then 1 / 2^(bits k*Gaps.pop v) else 0 := by
  unfold decodeAll accept
  refine (independent (fun i z => read (v i) z) (fun i => keep (v i)) y).trans ?_
  simp only [single,Fintype.prod_ite_zero,prod_div_distrib,prod_const_one,
    prod_pow_eq_pow_sum,funext_iff,chosen,Gaps.pop,mul_sum]
  simp

end Lottery

end UnitaryQFT.Preprocessing.Wired
