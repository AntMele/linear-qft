import UnitaryQFT.Gaps.Tape

/-! A circuit for selecting rows. The number of gates and the number of auxiliary qubits are both linear in the input width. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Gaps

open BitPlans BitPlans.Code Compact Sampling
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


open Order

def cell (w : ℕ) (i : Fin (m+1)) : Code (compute w i) (38000*(w+1)) := by
  cases i using Fin.cases with
  | zero =>
    exact (read (f:=fun z : Input m w 0 => z.1.1) (r:=fun j => Sum.inr (Sum.inl (Sum.inl j)))
      (fun _ _ => rfl) (wordOrder w)).weaken (by omega)
  | succ i =>
    let c := read (f:=fun z : Input m w i.succ => z.2 (prev i))
      (r:=fun j => Sum.inr (Sum.inr (prev i,j))) (fun _ _ => rfl) (wordOrder w)
    let z := read (f:=fun z : Input m w i.succ => z.1.2 i)
      (r:=fun j => Sum.inr (Sum.inl (Sum.inr (i,j)))) (fun _ _ => rfl) (wordOrder w)
    let f := c.thenDo (wordOrder w) (isZero w)
    let y := c.minus (number 1 w _)
    refine ((selectBy (wordOrder w) f z y).same ?_).weaken (by omega)
    intro x
    change _ = next (x.2 (prev i)) (x.1.2 i)
    simp [next]

def tapeCode (m w : ℕ) : Code (tape (m:=m) (w:=w)) ((m+1)*(9*(38000*(w+1))+7*w)) :=
  build (wordOrder w) (cell w) (causal m w)

def resultCode (m w : ℕ) :
    Code (result (m:=m) (w:=w)) (6*w+m*(9*(7*w+34000*(w+1))+7)) := by
  let c := read (f:=fun z : Tape m w => z (Fin.last m))
    (r:=fun j => Sum.inr (Fin.last m,j)) (fun _ _ => rfl) (wordOrder w)
  let d := vector (Index.fin m) (v:=fun i (z : Tape m w) => decide (z i.castSucc = 0))
    (fun i => (isZero w).pre (u:=fun z : Tape m w => z i.castSucc)
      (r:=fun j => Sum.inr (i.castSucc,j)) (fun _ _ => rfl) (wordOrder w))
  exact c.both d

def code (m w : ℕ) :
    Code (run (m:=m) (w:=w)) (660000*((m+1)*(w+1))) :=
  (((tapeCode m w).thenDo (arrOrder (Equiv.refl _) (wordOrder w)) (resultCode m w)).same
    from_tape).weaken (by ring_nf;omega)

end Gaps

end UnitaryQFT.Preprocessing.Wired
