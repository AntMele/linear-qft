import UnitaryQFT.BitPlans.Panel

/-! The probability exponent charges k bits for each nonempty group, including the final padded group. -/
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

def occupiedGroups (n k : ℕ) :
    Code (fun x : Panel n k => fun i => decide (x i ≠ Sparse.blank)) (n*(308000*(k+1))) := by
  let c (i : Fin n) := (nonblank k).pre (reads_item i (Fin k → Bool)) (lineOrder k)
  exact (vector (Index.fin n)
    (v:=fun i (x : Panel n k) => decide (x i ≠ Sparse.blank)) c).weaken
    (Nat.mul_le_mul_left n (by omega))

def exponentCode (a n k d : ℕ) :
    Code (fun x : Panel n k => (Sparse.exponent a x : Word d))
      (310000*(n+1)*(k+1)*(d+1)) := by
  let w := (occupiedGroups n k).thenDo (lineOrder n) (weighted (Index.fin n) d k)
  let c := (constant (Panel n k) d (a+n)).plus w
  refine (c.same (v:=fun x => (Sparse.exponent a x : Word d)) ?_).weaken ?_
  · intro x
    simp [wt,Sparse.exponent,Sparse.active]
  · simp only [Index.fin]
    ring_nf
    omega

end Code

end BitPlans

end UnitaryQFT.Preprocessing.Wired
