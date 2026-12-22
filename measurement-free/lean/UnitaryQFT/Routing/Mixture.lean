import UnitaryQFT.Routing.Receipt

/-! An ordinary row contributes its short phase. A correction contributes either three quarters or minus one half, with the empty cubic term omitted. -/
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

def activeTriple (k : ℕ) :
    Code (fun z : Descriptor k => decide (decode z ≠ some (.inr (none,none,none))))
      (130000*(k+2)) := by
  let c := yesCode k
  let a := (cubicCode k).inv.disj ((c 0).disj ((c 1).disj (c 2)))
  refine (a.same ?_).weaken (by omega)
  intro z
  cases decode z with
  | none => rfl
  | some x =>
    cases x with
    | inl j => rfl
    | inr x =>
      obtain ⟨x,y,z⟩ := x
      cases x <;> cases y <;> cases z <;> rfl

variable [Reg A] [Fintype A] [DecidableEq A]

def quarters (e : Pos A ≃ Fin a) :
    Block (fun _ : A => 3/4) 1100000 :=
  ((Block.midpoint e (Block.one A) (Block.one A).scaled).same
    (fun _ => by norm_num)).bound (by decide)

def minusHalf (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Block (fun _ : A => -1/2) 800 :=
  ((Block.sign (fixed true A)).scaled.same (fun _ => rfl)).bound (by decide)

def coeffBlock (s t : ℕ) :
    Block (fun z : Line s t => if decide (decode z.2.1 ≠ some (.inr (none,none,none)))
      then (-1:ℂ)/2 else 0) (1200000*(s+t+2)) := by
  let r := root (Line s t)
  exact (Routing.filter (minusHalf _) (r.snd.fst.project (header _) (activeTriple _))).bound
    (by omega)

def priceMix (d : ℕ) := 35000000000 + 76*Drawing.fee d

set_option maxHeartbeats 600000 in
def mixBlock (q : Ready p (s+t) h b d) :
    Block (fun z : Line s t => Events.mix (p:=p) h b d z.1 (decode z.2.1))
      (priceMix d*p) := by
  let r := root (Line s t)
  let e := linePins s t
  let c := r.snd.fst.project (header _) (cubicCode _)
  let a := r.snd.fst.project (header _) (selectedCode _)
  let y := Block.choose e c (coeffBlock s t) (quarters e)
  let v := r.fst.act (gridCodec s t).pins (localPhase q)
  refine ((Block.choose e a y v).same ?_).bound ?_
  · intro z
    rw [show r.snd.fst.get z = z.2.1 from rfl]
    cases decode z.2.1 with
    | none => rfl
    | some x =>
      cases x with
      | inl _ => rfl
      | inr x => by_cases hv : x = (none,none,none) <;> simp [hv,Events.mix]
  · have := q.grid
    have := q.large
    unfold priceMix
    ring_nf
    omega

end Routing

end UnitaryQFT.Preprocessing.Wired
