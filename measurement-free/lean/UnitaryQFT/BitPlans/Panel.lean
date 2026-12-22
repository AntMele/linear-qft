import UnitaryQFT.BitPlans.Quantify
import UnitaryQFT.Encoding.GroupBitsWeight

/-! One flag selects each group of literal bits. Check the encoding separately so a rejected string also has a well-defined output. -/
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

def lineOrder (k : ℕ) : Pos (Fin k → Bool) ≃ Fin k := flags (Index.fin k)

def panelOrder (n k : ℕ) : Pos (Panel n k) ≃ Fin (n*k) :=
  arrOrder (Equiv.refl _) (lineOrder k)

def flagOrder (n k : ℕ) : Pos (Sparse.Flags n k) ≃ Fin (n*(1+k)) :=
  arrOrder (Equiv.refl _) (joinOrder boolOrder (lineOrder k))

def nonblank (k : ℕ) :
    Code (fun x : Fin k → Bool => decide (x ≠ Sparse.blank)) (34120*(k+1)) := by
  refine ((allOff (Index.fin k)).inv.same (v:=fun x => decide (x ≠ Sparse.blank))
    ?_).weaken (by simp only [Index.fin]; omega)
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [funext_iff,Sparse.blank]

def group (k : ℕ) :
    Code (fun x : Bool × (Fin k → Bool) => Sparse.literal x) (466*k) := by
  let c (j : Fin k) := (wire (A:=Bool × (Fin k → Bool)) (Sum.inl ())).meet
    (wire (A:=Bool × (Fin k → Bool)) (Sum.inr (j,())))
  refine ((vector (Index.fin k) (v:=fun j (x:Bool × (Fin k → Bool)) => x.1 && x.2 j)
    c).same (v:=Sparse.literal) ?_).weaken (by simp only [Index.fin]; omega)
  rintro ⟨(_|_),x⟩ <;> rfl

def groups (n k : ℕ) : Code (readGroups (n:=n) (k:=k)) (n*(4300*k+63)) := by
  let c (i : Fin n) := (group k).pre (reads_item i (Bool × (Fin k → Bool))) (joinOrder boolOrder (lineOrder k))
  refine (gather (Index.fin n) (lineOrder k) (v:=fun i (x : Sparse.Flags n k) =>
    Sparse.literal (x i)) c).weaken (Nat.mul_le_mul_left n ?_)
  omega

def validGroup (k : ℕ) : Code (validFlag (k:=k)) (34300*(k+1)) :=
  ((wire (A:=Bool × (Fin k → Bool)) (Sum.inl ())).inv.disj
    ((nonblank k).pre (reads_right Bool _) (lineOrder k))).weaken (by omega)

def validGroups (n k : ℕ) :
    Code (fun b : Sparse.Flags n k => decide (clean b)) (350000*(n+1)*(k+1)) := by
  let c (i : Fin n) := (validGroup k).pre (reads_item i (Bool × (Fin k → Bool))) (joinOrder boolOrder (lineOrder k))
  refine ((every (Index.fin n) (v:=fun i (x : Sparse.Flags n k) => validFlag (x i)) c).same
    (v:=fun x => decide (clean x)) (by intro x; apply Bool.eq_iff_iff.mpr; simp [clean])).weaken ?_
  simp only [Index.fin]
  ring_nf; omega

end Code

end BitPlans

end UnitaryQFT.Preprocessing.Wired
