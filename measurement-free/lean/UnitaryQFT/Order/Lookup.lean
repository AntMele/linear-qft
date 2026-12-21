import UnitaryQFT.Order.Answer

/-! Requests, full tables and sparse tables all use this lookup circuit. Missing headers give zero, and repeated requests require no extra table copies. -/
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


def rowOrder (e : Pos A ≃ Fin a) (q : ℕ) : Pos (Row q A) ≃ Fin (q+(1+a)) :=
  joinOrder (wordOrder q) (joinOrder boolOrder e)

abbrev Request (n q : ℕ) (A : Type) := Rows n q A × Rows n q A

@[inline] def resolve (e : Pos A ≃ Fin a) (q : ℕ) (i : Fin n) :
    Code (fun z : Request n q A => lookupAt (z.1 i) (z.2 i)) (70000*(q+a+1)) := by
  let l := Code.read (r:=fun j => Sum.inr (Sum.inl (i,Sum.inl j)))
    (f:=fun z : Request n q A => (z.1 i).1) (fun _ _ => rfl) (wordOrder q)
  let r := Code.read (r:=fun j => Sum.inr (Sum.inr (i,Sum.inl j)))
    (f:=fun z : Request n q A => (z.2 i).1) (fun _ _ => rfl) (wordOrder q)
  let v := wire (A:=Request n q A) (Sum.inr (i,Sum.inr (Sum.inl ())))
  let x := Code.read (r:=fun j => Sum.inr (Sum.inr (i,Sum.inr (Sum.inr j))))
    (f:=fun z : Request n q A => (z.2 i).2.2) (fun _ _ => rfl) e
  let t := Code.read (r:=fun _ => Sum.inl false)
    (f:=fun _ : Request n q A => zeros A) (fun _ j => at_zero j) e
  exact (selectBy e (v.inv.meet (equal r l)) x t).weaken (by omega)

def sweepBudget (n u q a : ℕ) := n*(u+1)*(700000*(q+a+1))

@[inline] def sweepCode (e : Pos A ≃ Fin a) (n u q : ℕ) :
    Code (sweep (A:=A) (q:=q) (n:=n) u) (sweepBudget n u q a) := by
  let ord := rowOrder e q
  let c := scanCode ord (v:=fun _ => Sum.inr (Sum.inr (Sum.inl ())))
    (skip:=skip) (fun _ _ => rfl) n u
  let g := Code.read (r:=Sum.inr) (f:=@id (Rows n q A)) (fun _ _ => rfl) (arr ord n)
  let z := gather (Index.fin n) e (v:=fun i (x : Request n q A) =>
    lookupAt (x.1 i) (x.2 i)) (resolve e q)
  refine ((g.both c).thenDo (joinOrder (arr ord n) (arr ord n)) z).weaken ?_
  simp only [Index.fin,sweepBudget];ring_nf;omega

def budget (n u q a : ℕ) := n*(u+1)^2*(2000000*(q+a+u+1))

@[inline] def lookup (e : Pos A ≃ Fin a) (u q : ℕ) (hn : n = 2^u) :=
  route (rowOrder e q) e (read_tag q A) u hn (sweepCode e n u q)

@[inline] def lookupCode (e : Pos A ≃ Fin a) (u q : ℕ) (hn : n = 2^u) :
    Code (lookup e u q hn).act (budget n u q a) := by
  refine (lookup e u q hn).code.weaken ?_
  unfold budget priceFor sweepBudget
  ring_nf;omega

theorem lookup_ok (e : Pos A ≃ Fin a) (hu : n = 2^u) {x : Rows n q A}
    {v : Word q → A} (h : Supplied x v) (i : Fin n) :
    (lookup e u q hu).act x i = v (x i).1 := by
  obtain ⟨g,hs,hg⟩ := (lookup e u q hu).sorted x
  obtain ⟨j,rfl⟩ := g.surjective i
  exact (hg j).trans (swept hu hs (h.reorder g) j)

end Order

end UnitaryQFT.Preprocessing.Wired
