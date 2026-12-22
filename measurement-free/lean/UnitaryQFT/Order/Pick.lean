import UnitaryQFT.Order.Compare

/-! After comparing the keys once, use the answer to select every bit of a record. In particular a long payload incurs no extra comparisons. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Order

open BitPlans BitPlans.Code
variable {A B I : Type} [Reg A] [Reg B] [Fintype I] [DecidableEq I]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {n w q a b k t u : ℕ}


@[inline] def assemble (e : Pos B ≃ Fin b) {f : A → B}
    (c : ∀ i : Pos B, Code (fun x => atBit (f x) i) n) :
    Code f (b*(9*n+14)) := by
  let t := vector (Index.fin b) (v:=fun i x => atBit (f x) (e.symm i))
    (fun i => c (e.symm i))
  let g (z : Fin b → Bool) : B := (Reg.enc (A:=B)).symm (z ∘ e)
  let r : Read (Fin b → Bool) B := fun i => Sum.inr (e i,())
  have hr : Reads r g := by
    intro z i
    change (Reg.enc (A:=B)) ((Reg.enc (A:=B)).symm _) i = z (e i)
    rw [Equiv.apply_symm_apply];rfl
  refine ((t.map hr (lineOrder b) e).same (v:=f) ?_).weaken (by simp only [Index.fin];ring_nf;omega)
  intro x
  apply bit_ext
  intro i
  rw [hr]
  change atBit (f x) (e.symm (e i)) = _
  rw [Equiv.symm_apply_apply]

abbrev Pair (A : Type) := Bool × A × A

def pick (z : Pair A) := if z.1 then z.2.1 else z.2.2

@[inline] def pickCode (e : Pos A ≃ Fin a) :
    Code (pick (A:=A)) (2040*a) := by
  refine (assemble (n:=221) (f:=pick (A:=A)) e ?_).weaken (by omega)
  intro i
  let u := wire (A:=Pair A) (Sum.inl ())
  let v := wire (A:=Pair A) (Sum.inr (Sum.inl i))
  let w := wire (A:=Pair A) (Sum.inr (Sum.inr i))
  refine (u.choose v w).same ?_
  rintro ⟨b,x,y⟩
  cases b <;> rfl

@[inline] def selectBy {f g : A → B} {h : A → Bool} (e : Pos B ≃ Fin b)
    (s : Code h k) (x : Code f n) (y : Code g t) :
    Code (fun z => if h z then f z else g z) (k+n+t+2042*b+1) :=
  ((s.both (x.both y)).thenDo (joinOrder boolOrder (joinOrder e e)) (pickCode e)).weaken (by omega)

@[inline] def earlier {f g : A → Word q} (x : Code f n) (y : Code g t) :
    Code (fun z => decide ((f z).val < (g z).val)) (n+t+1202*(q+1)) :=
  ((x.both y).thenDo (bothOrder q) (before q)).weaken (by omega)

@[inline] def equal {f g : A → Word q} (x : Code f n) (y : Code g t) :
    Code (fun z => decide (f z = g z)) (n+t+68940*(q+1)) :=
  (((x.minus y).thenDo (wordOrder q) (isZero q)).same
    (v:=fun z => decide (f z = g z)) (by intro z;simp [sub_eq_zero])).weaken (by omega)

end Order

end UnitaryQFT.Preprocessing.Wired
