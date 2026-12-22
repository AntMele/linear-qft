import HexagonV2.Correction.Generator
import UnitaryQFT.Grouped.Error

/-!
# A fixed-width description of an input-output bit product

Two bits select the four kinds of products. One additional word
selects a binary digit of the common scalar.
-/

noncomputable section
namespace HexagonV2.Atoms
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Correction
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D : ℕ}


/-- The two flags select a high output and the negative sign. -/
abbrev Item (p : ℕ) := (Bool × Bool) × Word p × Word p × Word p
abbrev Label (p : ℕ) := Item p × Word (p+5)

def hi (d : Item p) := d.1.1
def neg (d : Item p) := d.1.2
def shift (d : Item p) := !hi d && neg d
def word (d : Item p) := d.2.1.val
def left (d : Item p) := d.2.2.1.val
def right (d : Item p) := d.2.2.2.val

def legal (q t g D i : ℕ) (d : Item p) : Prop :=
  word d < g ∧ q*word d / 2^D = i ∧
  left d < (if shift d then t else q*word d) ∧
  (if hi d then (if neg d then right d = t else right d < t) else right d < q)

def cost (q : ℕ) (d : Item p) : ℕ :=
  (if hi d then 0 else q) + (if shift d then 0 else q*word d) + q
    - left d - right d - 3

def exponent (q : ℕ) (a : Label p) := cost q a.1 + (a.2.val+1)
def sign (d : Item p) := if neg d then -Complex.I else Complex.I

def lowTest (x : Data q g) (d : Item p) :=
  if h : word d < g then
    (if shift d then (x.2 ⟨word d,h⟩).val else x.1.val).testBit (left d)
  else false

def highTest (y : Data q g) (d : Item p) :=
  if h : word d < g then
    (if hi d then (y.2 ⟨word d,h⟩).val else Correction.right ⟨word d,h⟩ y).testBit (right d)
  else false

def selected (t D i : ℕ) (x y : Data q g) (a : Label p) : Prop :=
  legal q t g D i a.1 ∧ lowTest x a.1 = true ∧ highTest y a.1 = true ∧ Circle.digit a.2 = true

def term (t D : ℕ) (x y : Data q g) (i : Fin m) (a : Label p) : ℂ :=
  if selected t D i.val x y a then sign a.1 / 2^exponent q a else 0

end HexagonV2.Atoms
