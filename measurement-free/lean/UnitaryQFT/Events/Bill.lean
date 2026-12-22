import UnitaryQFT.Events.Register

/-! The prefix test uses only two counters from the occupied slots and two counters from the row descriptors. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Events

open Compact Sampling Strips Digits Lottery Drawing
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}

variable {x : Boxes m s t} {y : Form m (s+t)} {v : Jobs n p s t} {a : Address m n}
variable (hk : s+t < p) (ha : Gather.Maps (send p x y) v a)
  (hv : Replicate.Copies (send p x y) v)

abbrev Rolls (n p s t : ℕ) := Fin n → Full p s t
abbrev Replies (m k : ℕ) := Request m → Report k

def debit (b : ℕ) (v : Jobs n p s t) (z : Rolls n p s t) :=
  ∑ r, if v.1 r then Strips.price (s+t) b (Lottery.select (z r).1) else 0

def draws (v : Jobs n p s t) (z : Rolls n p s t) :=
  ∑ r, if v.1 r then Strips.coins p (Lottery.select (z r).1) else 0

def spent (y : Form m (s+t)) (v : Jobs n p s t) (z : Rolls n p s t) :=
  draws v z + Lottery.fee (p+1) y + overhead y

def passes (b : ℕ) (y : Form m (s+t)) (v : Jobs n p s t) (z : Rolls n p s t) (r : Pad p) :=
  decide (spent y v z ≤ debit b v z) && decide (debit b v z ≤ 3*2^p) &&
  decide (silent (debit b v z - spent y v z) r)

include hk ha hv

theorem debit_eq (b : ℕ) (z : Rolls n p s t) :
    debit b v z = total b (restore (selectedPicks (fetch y a z))) := by
  rw [Lottery.paid]
  exact sum_rank hk ha hv (fun _ z => Strips.price (s+t) b (Lottery.select z.1)) z

theorem spent_eq (z : Rolls n p s t) :
    spent y v z = used (restore (selectedPicks (fetch y a z))) := by
  have he : draws v z = rolls (restore (selectedPicks (fetch y a z))) := by
    rw [rolled]
    exact sum_rank hk ha hv (fun _ z => Strips.coins p (Lottery.select z.1)) z
  rw [spent,Lottery.used,he,describe_restore]

theorem passes_eq (b : ℕ) (z : Rolls n p s t) (r : Pad p) :
    passes b y v z r = permit b (restore (selectedPicks (fetch y a z))) r := by
  rw [passes,spent_eq hk ha hv,debit_eq hk ha hv]
  rfl

end Events

end UnitaryQFT.Preprocessing.Wired
