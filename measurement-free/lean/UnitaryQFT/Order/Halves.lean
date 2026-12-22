import UnitaryQFT.Order.Pick

/-! Cut the record array in half and work on the two halves independently. Joining, reversing and cutting arrays use only fixed wire maps. -/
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


open Voting.Sort

def Permutes (x y : Fin n → A) : Prop := ∃ e : Equiv.Perm (Fin n), ∀ i, y i = x (e i)

omit [Reg A] [Fintype A] [DecidableEq A] in
theorem Permutes.trans {x y z : Fin n → A} (h : Permutes x y) (k : Permutes y z) :
    Permutes x z := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  exact ⟨f.trans e,fun i => (hf i).trans (he (f i))⟩

def splice (x y : Fin n → A) (i : Fin (n+n)) :=
  Sum.elim x y (finSumFinEquiv.symm i)

omit [Reg A] [Fintype A] [DecidableEq A] in
@[simp] theorem splice_L (x y : Fin n → A) (i : Fin n) : splice x y (L i) = x i := by
  change Sum.elim x y (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = _
  rw [Equiv.symm_apply_apply];rfl

omit [Reg A] [Fintype A] [DecidableEq A] in
@[simp] theorem splice_R (x y : Fin n → A) (i : Fin n) : splice x y (R i) = y i := by
  change Sum.elim x y (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = _
  rw [Equiv.symm_apply_apply];rfl

omit [Reg A] [Fintype A] [DecidableEq A] in
theorem join_perm (x : Fin (n+n) → A) {y z : Fin n → A}
    (hy : Permutes (x ∘ L) y) (hz : Permutes (x ∘ R) z) :
    Permutes x (splice y z) := by
  obtain ⟨e,he⟩ := hy
  obtain ⟨f,hf⟩ := hz
  let s : Fin n ⊕ Fin n ≃ Fin (n+n) := finSumFinEquiv
  refine ⟨(s.symm.trans (Equiv.sumCongr e f)).trans s,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := s.surjective i
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  cases j with
  | inl i => exact (splice_L _ _ i).trans (he i)
  | inr i => exact (splice_R _ _ i).trans (hf i)

@[inline] def arr (e : Pos A ≃ Fin a) (n : ℕ) :
    Pos (Fin n → A) ≃ Fin (n*a) := arrOrder (Equiv.refl _) e

@[inline] def shuffle (e : Pos A ≃ Fin a) (f : Fin n → Fin k) :
    Code (fun z : Fin k → A => z ∘ f) (6*(n*a)) :=
  read (r:=fun j => Sum.inr (f j.1,j.2)) (fun _ _ => rfl) (arr e n)

@[inline] def spliceCode (e : Pos A ≃ Fin a) (n : ℕ) :
    Code (fun z : (Fin n → A) × (Fin n → A) => splice z.1 z.2) (6*((n+n)*a)) := by
  let r : Read ((Fin n → A) × (Fin n → A)) (Fin (n+n) → A) := fun j =>
    .inr (Sum.elim (fun i => Sum.inl (i,j.2)) (fun i => Sum.inr (i,j.2))
      (finSumFinEquiv.symm j.1))
  refine read (r:=r) ?_ (arr e _)
  rintro ⟨x,y⟩ ⟨i,p⟩
  change atBit (splice x y i) p = _
  simp only [r,splice]
  cases (finSumFinEquiv (m:=n) (n:=n)).symm i <;> rfl

@[inline] def halves (e : Pos A ≃ Fin a) {f g : (Fin n → A) → Fin n → A}
    (p : Code f k) (t : Code g b) :
    Code (fun z : Fin (n+n) → A => splice (f (z ∘ L)) (g (z ∘ R)))
      (k+b+28*n*a) := by
  let r := (shuffle e (Fin.castAdd n : Fin n → Fin (n+n))).thenDo (arr e n) p
  let s := (shuffle e (Fin.natAdd n : Fin n → Fin (n+n))).thenDo (arr e n) t
  refine ((r.both s).thenDo (joinOrder (arr e n) (arr e n)) (spliceCode e n)).weaken ?_
  ring_nf;omega

end Order

end UnitaryQFT.Preprocessing.Wired
