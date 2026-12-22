import UnitaryQFT.Compact.Packets

/-! Only the flags are recomputed during the routing rounds. We copy every payload once, so the cost is linear in the combined lengths of the records and their addresses. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Compact

open BitPlans Encoder LinearQFT.Decoder
variable {m n d b k i w : ℕ}

variable {a : Ports m n d} {x : Marks m} {R : ℝ}


open Code

def order (m w : ℕ) : Pos (Records m w) ≃ Fin (m+m*w) :=
  joinOrder (lineOrder m) ((Index.fin m).bits w)

def used (a : Ports m n d) :
    Code (busy a) (6*(m*d+m)+m*d+m + m*d*4701+n*1+6*n) := by
  let c : Code (fun p : Edges m d => (p,fun _ : Fin m => (1:Word 1))) (6*(m*d+m)) :=
    (read (r:=fun j => Sum.elim (fun q => .inr q) (fun _ => .inl true) j)
      (f:=fun p : Edges m d => (p,fun _ : Fin m => (1:Word 1)))
      (by
        rintro p (j|⟨t,i⟩)
        · rfl
        · change bit (1:Word 1) (i:Fin 1).val = true
          change Fin 1 at i
          rw [show i = (0:Fin 1) from Subsingleton.elim _ _]
          exact (by decide : bit (1:Word 1) 0 = true))
      (joinOrder (flags (edgeOrder m d)) ((Index.fin m).bits 1))).weaken (by
        change 6*(m*d+m*1) ≤ _;omega)
  let t := transmitCode 1 (edgeOrder m d) Prod.fst (dest a)
  let r := c.thenDo (joinOrder (flags (edgeOrder m d)) ((Index.fin m).bits 1)) t
  refine (r.map (r:=fun j : Pos (Marks n) => .inr (j.1,(0:Fin 1))) (h:=fun y : Words n 1 => fun i => bit (y i) 0)
    (fun _ _ => rfl) ((Index.fin n).bits 1) (lineOrder n)).weaken ?_
  simp only [Index.fin,Index.prod,edgeOrder];omega

def moving (d b : ℕ) := price d b + 10000*(d+1)

def moveCode (a : Ports m n d) (b : ℕ) (h : Valid a b R) (k w : ℕ) :
    Code (move (w:=w) a k) (m*moving d b*(k+w+1)) := by
  let e := edgeOrder m d
  let c := (routing a b h k).pre (reads_left _ (Words m w)) (lineOrder m)
  let p := c.both (read (reads_right (Marks m) (Words m w)) ((Index.fin m).bits w))
  let t := (used a).pre (reads_left _ (Words m w)) (flags e)
  let s := t.both (transmitCode w e Prod.fst (dest a))
  refine ((p.thenDo (joinOrder (flags e) ((Index.fin m).bits w)) s).same
    (v:=move a k) (by intro x;rfl)).weaken ?_
  have hn := h.fewer
  change m*d+m*w+(7*m+m*price d b*(k+1)+6*(m*w))+
    (7*(m*d)+(6*(m*d+m)+m*d+m+m*d*4701+n*1+6*n)+m*d*(4700*w+1)) ≤ _
  unfold moving
  ring_nf;omega

end Compact

end UnitaryQFT.Preprocessing.Wired
