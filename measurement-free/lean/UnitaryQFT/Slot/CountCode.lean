import UnitaryQFT.Slot.Evaluate

/-! The position test uses the full counter. We keep only the low bits for computing the prefix length after this test. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Slot

open BitPlans BitPlans.Code Order Compact Sampling Reciprocal Digits
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}


def cnt (K p : ℕ) : Code (fun z : Query K p => z.2.1) (6*width p) :=
  Code.read (r:=fun j => .inr (.inr (.inl j))) (fun _ _ => rfl) (wordOrder _)

def posCost (K p : ℕ) := 7*sliceWidth K p + cost K (locCost p) (width p)
def pos (K p : ℕ) :
    Code (fun z : Query K p => (↑(positions z.2):Count p)) (posCost K p) :=
  (locations K p).pre (u:=@Prod.snd (Pick K p) (Slice K p))
    (r:=fun j => .inr (.inr j)) (fun _ _ => rfl) (sliceOrder K p)

def validCost (K p : ℕ) :=
  width p+6*width p+34000*(width p+1) + (width p+posCost K p+34000*(width p+1)) + 39

def validCode (hb : K ≤ 2^p) :
    Code (valid (K:=K) (p:=p)) (validCost K p) := by
  let c := (cnt K p).thenDo (wordOrder (width p)) (leConst (width p) K)
  let d := (pos K p).thenDo (wordOrder (width p)) (leConst (width p) (2^p))
  refine (c.meet d).same ?_
  intro z
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (positions_fit hb z.2)]
  rfl

def countCost (K p : ℕ) :=
  (7*p+6*(7+p)+6*(7+p)+277*(7+p)+2) +
    (width p+6*width p+6*(7+p) + (width p+posCost K p+6*(7+p)))

def countCode (hb : K ≤ 2^p) :
    Code (counts (K:=K) (p:=p)) (countCost K p) := by
  let b := 7+p
  let a := (liftWidth p b).pre (u:=fun z : Query K p => z.1.1)
    (r:=fun j => .inr (.inl (.inl j))) (fun _ _ => rfl) (wordOrder p)
  let y := a.plus (number 1 b (Query K p))
  let hi := (cnt K p).thenDo (wordOrder _) (liftWidth _ b)
  let lo := (pos K p).thenDo (wordOrder _) (liftWidth _ b)
  refine (y.both (hi.both lo)).same ?_
  intro z
  dsimp only [counts]
  rw [Nat.cast_add,Nat.cast_one,ZMod.val_natCast,Nat.mod_eq_of_lt (positions_fit hb z.2)]

def coinWidth (p : ℕ) := 6 + Sampling.reserve p
def coinOrder (p : ℕ) : Pos (Sampling.Test (Sampling.reserve p)) ≃ Fin (coinWidth p) :=
  joinOrder (wordOrder _) (wordOrder _)

def sourceWidth (K p : ℕ) := queryWidth K p + coinWidth p
def sourceOrder (K p : ℕ) : Pos (Source K p) ≃ Fin (sourceWidth K p) :=
  joinOrder (queryOrder K p) (coinOrder p)

end Slot

end UnitaryQFT.Preprocessing.Wired
