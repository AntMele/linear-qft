import UnitaryQFT.Routing.Raw

/-! Compare each selected row with its canonical encoding and reject any unused nonzero fields. -/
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

@[inline] def eqCode {A : Type} [Reg A] [DecidableEq A] [Fintype A]
    (e : Pos A ≃ Fin b) :
    Code (fun z : A × A => decide (z.1 = z.2)) (35000*(b+1)) := by
  let c := noneSet (Index.fin b) (v:=fun i (z : A × A) =>
    atBit z.1 (e.symm i) ^^ atBit z.2 (e.symm i)) (fun i =>
      (wire (A:=A × A) (Sum.inl (e.symm i))).xor (wire (A:=A × A) (Sum.inr (e.symm i))))
  refine (c.same ?_).weaken (by simp only [Index.fin]; omega)
  rintro ⟨x,y⟩
  apply Bool.eq_iff_iff.mpr
  have hx (a b : Bool) : (a ^^ b) = false ↔ a = b := by cases a <;> cases b <;> decide
  simp only [decide_eq_true_eq,hx]
  exact ⟨fun h => bit_ext (fun j => by simpa using h (e j)),fun h => by simp [h]⟩

def canonical (k : ℕ) :
    Code (fun z : Lottery.Bits k => decide (Lottery.encode (Lottery.decode z) = z))
      (370000*(k+2)) := by
  let e := bitPins k
  let c := (canonCode k).both ((root (Lottery.Bits k)).read e)
  exact (c.thenDo (joinOrder e e) (eqCode e)).weaken (by omega)

def keepCode (k : ℕ) :
    Code (fun z : Descriptor k => keep z.1 z.2) (380000*(k+2)) := by
  let r := root (Descriptor k)
  let c := r.snd.project (bitPins k) (canonical k)
  refine ((r.fst.flag.choose c (fixed true _)).same ?_).weaken (by omega)
  exact fun _ => rfl

def acceptCode (m k : ℕ) :
    Code (fun z : Rows m k => decide (∀ i, keep (z i).1 (z i).2 = true))
      (4000000*((m+1)*(k+2))) := by
  let r := root (Rows m k)
  let f := every (Index.fin m) (v:=fun i (z : Rows m k) => keep (z i).1 (z i).2)
    (fun i => (r.idx i).project (header k) (keepCode k))
  exact (f.same (fun _ => Bool.eq_iff_iff.mpr (by simp))).weaken (by
    simp only [Index.fin];ring_nf;omega)

def validCode (m k p : ℕ) :
    Code (valid (m:=m) (k:=k) (w:=p+1)) (6500000*((m+1)*(p+k+2))) := by
  let r := root (Coins m k p)
  let c := r.fst.project (gapPins m (p+1)) (Gaps.code m (p+1))
  let a := root (Gaps.Result m (p+1))
  let f := c.thenDo (joinOrder (wordOrder (p+1)) (Code.flags (Index.fin m)))
    (a.fst.project (wordOrder (p+1)) (isZero (p+1)))
  let d := (rawCode m k p).thenDo (rowsPins m k) (acceptCode m k)
  refine ((f.meet d).same ?_).weaken (by simp only [Index.fin];ring_nf;omega)
  intro z
  unfold valid Lottery.accept raw
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  rfl

end Routing

end UnitaryQFT.Preprocessing.Wired
