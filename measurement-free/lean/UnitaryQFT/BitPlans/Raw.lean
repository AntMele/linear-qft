import UnitaryQFT.BitPlans.Panel
import UnitaryQFT.Encoding.SelectorTerms

/-! A physical seed uses a two-bit tag, the term index, the flagged groups and an independent comparison word. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace BitPlans

variable {A B D I : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [Fintype I] [DecidableEq I]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {a b d n m k s : ℕ} {f : A → B} {g : A → D} {h : B → D}

namespace Code

open Encoding.Sparse

def rawOrder (a n k m : ℕ) :
    Pos (Raw a n k m) ≃ Fin (2+(a+(n*(1+k)+m))) :=
  joinOrder (wordOrder 2) (joinOrder (wordOrder a) (joinOrder (flagOrder n k) (wordOrder m)))

def selectionOrder (a n k : ℕ) :
    Pos (Selection a n k) ≃ Fin (2+(a+n*k)) :=
  joinOrder bitsTwo (joinOrder (wordOrder a) (panelOrder n k))

def seedTag (a n k m : ℕ) :
    Code (fun u : Raw a n k m => decide ((rawSeed u).1 = 0)) 110000 := by
  let c := (leConst 2 0).pre (reads_left (Word 2) (Word a × Sparse.Flags n k × Word m))
    (wordOrder 2)
  refine (c.same (v:=fun u => decide ((rawSeed u).1 = 0)) ?_).weaken (by omega)
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,Fin.ext_iff]
  change x.1.val ≤ 0 ↔ x.1.val = 0
  omega

def seedIndex (a n k m : ℕ) : Code (fun u : Raw a n k m => u.2.1) (6*a) :=
  read (r:=fun j => .inr (Sum.inr (Sum.inl j))) (fun _ _ => rfl) (wordOrder a)

def seedWord (a n k m : ℕ) : Code (fun u : Raw a n k m => u.2.2.2) (6*m) :=
  read (r:=fun j => .inr (Sum.inr (Sum.inr (Sum.inr j)))) (fun _ _ => rfl) (wordOrder m)

def seedGroups (a n k m : ℕ) :
    Code (fun u : Raw a n k m => readGroups u.2.2.1) (4400*n*(k+1)) := by
  have h : Reads (A:=Raw a n k m) (B:=Sparse.Flags n k)
    (fun j => .inr (Sum.inr (Sum.inr (Sum.inl j)))) (fun u => u.2.2.1) := fun _ _ => rfl
  refine ((groups n k).pre h (flagOrder n k)).weaken ?_
  ring_nf; omega

def seedClean (a n k m : ℕ) :
    Code (fun u : Raw a n k m => decide (clean u.2.2.1)) (351000*(n+1)*(k+1)) := by
  have h : Reads (A:=Raw a n k m) (B:=Sparse.Flags n k)
    (fun j => .inr (Sum.inr (Sum.inr (Sum.inl j)))) (fun u => u.2.2.1) := fun _ _ => rfl
  refine ((validGroups n k).pre h (flagOrder n k)).weaken ?_
  ring_nf; omega

end Code

end BitPlans

end UnitaryQFT.Preprocessing.Wired
