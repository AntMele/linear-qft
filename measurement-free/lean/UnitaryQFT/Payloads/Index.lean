import UnitaryQFT.Pivots.Binary
import UnitaryQFT.Encoding.ControlIndex

/-! Compute the chosen position once and use it to read the same bit in every auxiliary word. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Payloads

variable {I J R O K : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq O] [DecidableEq K]
  {n d m s a b l k t q : ℕ}


def decodeIndex (a s : ℕ) :
    Code (oneHot (a:=a) s) (s*(9*(68100*(a+1))+7)) :=
  Code.vector (Index.fin s) (v:=fun i (u : Word a) => decide (u.val = i.val))
    (fun i => Code.eqConst a i.val)

def selected (q : Index K) (s : ℕ) :
    Code (selectBits (K:=K) (s:=s)) (q.count*(316000*(s+1))) := by
  let f := fun (i : K) (j : Fin s) (v : Encoding.Bits s × V K s) =>
    !(v.1 j && bit (v.2 i) (s-(j.val+1)))
  let c : ∀ i j, Code (f i j) 71 := fun i j =>
    ((Code.wire (A:=Encoding.Bits s × V K s) (Sum.inl (j,()))).meet
      (Code.wire (A:=Encoding.Bits s × V K s)
        (Sum.inr (i,(⟨s-(j.val+1),by omega⟩:Fin s))))).inv
  refine (Code.vector q (n:=s*(9*71+34288)+34100+20)
    (v:=fun i (v : Encoding.Bits s × V K s) => selectBits v i) ?_).weaken
    (Nat.mul_le_mul_left _ (by omega))
  intro i
  exact (Code.every (Index.fin s) (v:=f i) (c i)).inv.same
    (by intro v; apply Bool.eq_iff_iff.mpr; simp [selectBits,f])

abbrev Level (K : Type) (a s : ℕ) := Word a × V K s

def readLevel (q : Index K) (a s : ℕ) : Code
    (fun v : Level K a s => selectBits (oneHot s v.1,v.2))
    (7*a+s*(9*(68100*(a+1))+8)+7*(q.count*s)+q.count*(316000*(s+1))) := by
  let c := (decodeIndex a s).pre (u:=fun x : Level K a s => x.1)
    (r:=fun p => .inr (.inl p)) (fun _ _ => rfl) (wordOrder a)
  let d := Code.read (f:=fun x : Level K a s => x.2)
    (r:=fun p => .inr (.inr p)) (fun _ _ => rfl) (q.bits s)
  refine ((c.both d).thenDo (joinOrder (Code.lineOrder s) (q.bits s))
    (selected q s)).weaken ?_
  ring_nf; omega

end Payloads

end UnitaryQFT.Preprocessing.Wired
