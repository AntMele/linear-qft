import UnitaryQFT.Multiplicity.Draw

/-! Compute the total degree once and erase the unused suffix of the candidate list at linear cost. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Multiplicity

variable {g p l k m n d s r a b i j K H q w : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}


abbrev WithDegree (K p : ℕ) := Slot.Count p × ListOf K p

def stripCode (p : ℕ) (j : Fin K) :
    Code (fun z : WithDegree K p => truncate z.1.val z.2 j) (400000*(p+1)) := by
  let z := Wires.root (WithDegree K p)
  let t := z.fst.project (wordOrder _) (leConst _ j.val)
  refine ((selectBy (wordOrder p) t.inv (z.snd.idx j).word (number 0 p (WithDegree K p))).same
    (v:=fun x => truncate x.1.val x.2 j) ?_).weaken (by unfold Slot.width;omega)
  intro x
  simp [truncate,z,Wires.root,Wires.fst,Wires.snd,Wires.idx]

def stripAll (p K : ℕ) : Code (fun z : WithDegree K p => truncate z.1.val z.2)
    (K*(9*(400000*(p+1))+7*p)) :=
  gather (Index.fin _) (wordOrder p)
    (v:=fun j (z : WithDegree K p) => truncate z.1.val z.2 j) (stripCode p)

def clipped (z : Pair g K p) : Pair g K p := (z.1,truncate (degree z.1) z.2)
def clipCost (g K p : ℕ) := 5000000*(g+K+1)*(p+1)

def clipCode (h : g ≤ 2^p) (K : ℕ) :
    Code (clipped (g:=g) (K:=K) (p:=p)) (clipCost g K p) := by
  let z := Wires.root (Pair g K p)
  let a := z.fst.project (arr (wordOrder p) g) (sumCode g p)
  let b := z.snd.read (arr (wordOrder p) K)
  let t := (a.both b).thenDo (joinOrder (wordOrder _) (arr (wordOrder p) K)) (stripAll p K)
  refine (((z.fst.read (arr (wordOrder p) g)).both t).same (v:=clipped) ?_).weaken ?_
  · intro x
    change (x.1,truncate (↑(degree x.1):Slot.Count p).val x.2) = _
    rw [ZMod.val_natCast_of_lt (sum_lt h x.1)]
    rfl
  · unfold clipCost sumCost Slot.cost Slot.width
    ring_nf;omega

end Multiplicity

end UnitaryQFT.Preprocessing.Wired
