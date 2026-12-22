import UnitaryQFT.Routing.Return
import UnitaryQFT.Drawing.Fixed

/-! Once the replies have returned, check strict ordering and the exceptional-term condition. A missing factor uses the short expansion. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Routing

open BitPlans BitPlans.Code Strips Drawing Lottery Events Compact
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


open Wires

abbrev Line (s t : ℕ) := Grid s t × Descriptor (s+t) × (Fin 3 → Report (s+t))
def linePins (s t : ℕ) :=
  joinOrder (gridCodec s t).pins (joinOrder (header (s+t)) (reportPins 3 (s+t)))

def highCode (k d : ℕ) (i : Fin 3) :
    Code (fun z : Descriptor k => decide (d ≤ size (tickets (decode z) i)))
      (80000*(k+2)) := by
  let c := (root (Lottery.Cell k)).snd.project (wordOrder _) (Code.test _ d false)
  refine (((recordCode k i).thenDo (cellPins k) c).inv.same ?_).weaken (by omega)
  intro x
  change (!decide ((Lottery.put _).2.val < d)) = _
  rw [←size_val]
  apply Bool.eq_iff_iff.mpr
  simp

def permitted (s t d : ℕ) (i : Fin 3) :
    Code (fun z : Line s t => allowed d (size (tickets (decode z.2.1) i)) (z.2.2 i))
      (82000*(s+t+2)) := by
  let r := root (Line s t)
  let c := r.snd.fst.project (header _) (highCode _ d i)
  let y := (r.snd.snd.idx i).snd.snd
  exact (y.fst.flag.inv.meet (c.disj y.snd.flag)).weaken (by omega)

def priceHead (d : ℕ) := 840000000 + 76*Drawing.budget d 0

def initialBlock (q : Ready p (s+t) h b d) (i : Fin 3) :
    Block (fun z : Line s t =>
      Events.initial (p:=p) h b d z.1 (tickets (decode z.2.1) i) (z.2.2 i))
      (priceHead d*p) := by
  let r := root (Line s t)
  let c := r.snd.fst.project (header _) (yesCode _ i)
  let a := Block.test (permitted s t d i)
  let z := r.fst.act (gridCodec s t).pins (basic q)
  refine ((Block.choose (linePins s t) c a z).same ?_).bound ?_
  · intro x
    change (if (tickets (decode x.2.1) i).isSome then
      (if allowed d (size (tickets (decode x.2.1) i)) (x.2.2 i) then (1:ℂ) else 0)
      else center p (s+t) h b d (volume x.1)/2) = _
    cases tickets (decode x.2.1) i <;> rfl
  · have := q.grid
    have := q.large
    unfold priceHead
    ring_nf
    omega

def turned (d : ℕ) := 7*(76*priceHead d + 1100000)

def headBlock (q : Ready p (s+t) h b d) (i : Fin 3) :
    Block (fun z : Line s t =>
      turn i (localHead (p:=p) h b d z.1 (decode z.2.1) i (z.2.2 i)))
      (turned d*p) := by
  let r := root (Line s t)
  let c := r.snd.fst.project (header _) (liveCode _ i)
  let v : Block (fun z : Line s t =>
      localHead (p:=p) h b d z.1 (decode z.2.1) i (z.2.2 i))
      ((76*priceHead d+1100000)*p) :=
    ((initialBlock q i).guard (linePins s t) c).bound
      (by have := q.grid;have := q.large;ring_nf;omega)
  by_cases hi : i = 2
  · exact (v.star.same (fun _ => by simp [Events.turn,hi])).bound (by unfold turned;rw [mul_assoc])
  · exact (v.same (fun _ => by simp [Events.turn,hi])).bound (by unfold turned;rw [mul_assoc];omega)

end Routing

end UnitaryQFT.Preprocessing.Wired
