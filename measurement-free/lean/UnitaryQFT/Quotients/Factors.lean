import UnitaryQFT.Quotients.Compare
import UnitaryQFT.Quotients.Geometric

/-! A marked row contributes one quotient comparison and as many remainder comparisons as its repetition count specifies. Inactive rows contribute one. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Quotients

variable {g p l k m n d s r a b i j K H q w J : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}
open Select


open Drawing Replicate
variable {t : ℕ}

abbrev Ledger (m t p : ℕ) := Replicate.Data m t (Entry p)
def pins (m t p : ℕ) := pinOrder (pack p) m t

noncomputable def lead (z : Entry p) := portion z.1
noncomputable def heads (x : Ledger m t p) := ∏ i, if x.1 i then lead (x.2 i).2 else 1
noncomputable def tails (x : Ledger m t p) := ∏ i, if x.1 i then ratioB (x.2 i).2 else 1
noncomputable def terms (x : Ledger m (p+5) p) :=
  ∏ i, if x.1 i then piece (x.2 i).2 (x.2 i).1 else 1

theorem terms_eq (x : Ledger m (p+5) p) :
    terms x = heads x * ∏ i, ratioB (x.2 i).2 ^ Replicate.amount x i := by
  rw [terms,heads,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases hi : x.1 i <;> simp [lead,Replicate.amount,hi,piece_eq]

theorem test_product {x : Ledger m (p+5) p} {y : Ledger n (p+5) p} (h : Copies x y) :
    heads x * tails y = terms x := by rw [terms_eq,tails,Tiles.replicated h]

def reduceBy {v : Word (b+1) → ℂ} (x : Block v g) :
    (r : ℕ) → Block (fun z => v z / 2^r) (g+4*r)
  | 0 => (x.same (by intro;simp)).bound (by omega)
  | r+1 => (((reduceBy x r).scaled).same (by intro;rw [div_div,pow_succ])).bound (by omega)

def per (p : ℕ) := 50000000*(p+1)

def first (p : ℕ) : Block (fun z : Bool × Entry p => if z.1 then lead z.2 else 1) (per p) := by
  let z := Wires.root (Bool × Entry p)
  let a := z.snd.fst.act (wordOrder _) (fraction (5*p))
  exact (a.guard (joinOrder boolOrder (pack p).pins) z.fst.flag).bound (by unfold per;omega)

def later (p : ℕ) : Block (fun z : Bool × Entry p => if z.1 then ratioB z.2 else 1) (per p) := by
  let z := Wires.root (Bool × Entry p)
  let a := z.snd.snd.act (wordOrder _) (reduceBy (fraction (2*p)) (3*p))
  exact (a.guard (joinOrder boolOrder (pack p).pins) z.fst.flag).bound (by unfold per;omega)

def localRead (t p : ℕ) (i : Fin m) :=
  let z := Wires.root (Ledger m t p)
  (z.fst.idx i).pair (z.snd.idx i).snd

def each (p : ℕ) := 51000000*(p+1)

def firstList (m t p : ℕ) : Block (heads (m:=m) (t:=t) (p:=p)) (m*each p) :=
  (Routing.product (fun i : Fin m => (localRead t p i).act (joinOrder boolOrder (pack p).pins)
    (first p))).bound (Nat.mul_le_mul_left _ (by unfold each per;omega))

def laterList (m t p : ℕ) : Block (tails (m:=m) (t:=t) (p:=p)) (m*each p) :=
  (Routing.product (fun i : Fin m => (localRead t p i).act (joinOrder boolOrder (pack p).pins)
    (later p))).bound (Nat.mul_le_mul_left _ (by unfold each per;omega))

end Quotients

end UnitaryQFT.Preprocessing.Wired
