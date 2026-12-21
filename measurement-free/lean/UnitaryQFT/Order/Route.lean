import UnitaryQFT.Order.Indices

/-! Sort by key, process the sorted rows, then sort by the original index. This costs two sorts even if many requests have the same key. -/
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
variable {key : A → Word q} {r : Read A (Word q)}


structure Routed (key : A → Word q) (f : (Fin n → A) → Fin n → B) (k : ℕ) where
  act : (Fin n → A) → Fin n → B
  code : Code act k
  sorted : ∀ x, ∃ e : Equiv.Perm (Fin n),
    Monotone (countKey key (x ∘ e)) ∧ ∀ j, act x (e j) = f (x ∘ e) j

def priceFor (n u q a b : ℕ) := n*(u+1)^2*(300000*(q+u+a+b+1))

@[inline] def retain (e : Pos A ≃ Fin a) (d : Pos B ≃ Fin b) (u : ℕ)
    {f : (Fin n → A) → Fin n → B} (c : Code f k) :
    Code (fun z : Fin n → Word u × A =>
      fun i => ((z i).1,f (fun j => (z j).2) i)) (k+7*n*(u+a+b)+6*(n*u)) := by
  let l := Code.read (r:=fun j => Sum.inr (j.1,Sum.inl j.2))
    (f:=fun z : Fin n → Word u × A => fun i => (z i).1)
    (fun _ _ => rfl) (arr (wordOrder u) n)
  let t := c.pre (r:=fun j => Sum.inr (j.1,Sum.inr j.2))
    (u:=fun z : Fin n → Word u × A => fun i => (z i).2) (fun _ _ => rfl) (arr e n)
  let w : Read ((Fin n → Word u) × (Fin n → B)) (Fin n → Word u × B) :=
    fun j => .inr (Sum.elim (fun p => .inl (j.1,p)) (fun p => .inr (j.1,p)) j.2)
  have hw : Reads w (fun z => fun i => (z.1 i,z.2 i)) := by
    rintro z ⟨i,p|p⟩ <;> rfl
  refine ((l.both t).map hw (joinOrder (arr (wordOrder u) n) (arr d n))
    (arr (joinOrder (wordOrder u) d) n)).weaken ?_
  ring_nf;omega

@[inline] def route (e : Pos A ≃ Fin a) (d : Pos B ≃ Fin b) (h : Reads r key)
    (u : ℕ) (hn : n = 2^u) {f : (Fin n → A) → Fin n → B} (c : Code f k) :
    Routed key f (k+priceFor n u q a b) := by
  let ra : Read (Word u × A) (Word q) := fun j =>
    Sum.elim Sum.inl (fun p => Sum.inr (Sum.inr p)) (r j)
  have ha : Reads ra (fun z => key z.2) := h.comp (reads_right _ _)
  let first := sortAll (joinOrder (wordOrder u) e) ha u hn
  let second := sortAll (joinOrder (wordOrder u) d)
    (r:=fun p => Sum.inr (Sum.inl p)) (key:=@Prod.fst (Word u) B) (fun _ _ => rfl) u hn
  let p := arr (joinOrder (wordOrder u) e) n
  let t := arr (joinOrder (wordOrder u) d) n
  let c₁ := (labelCode e n u).thenDo p first.code
  let c₂ := (c₁.thenDo p (retain e d u c)).thenDo t second.code
  let out := c₂.map (r:=fun j => Sum.inr (j.1,Sum.inr j.2))
    (h:=fun z : Fin n → Word u × B => fun i => (z i).2) (fun _ _ => rfl) t (arr d n)
  refine ⟨_,out.weaken ?_,?_⟩
  · unfold priceFor mergePrice price
    ring_nf;omega
  intro x
  let y := first.act (label u x)
  obtain ⟨g,hg⟩ := first.perm (label u x)
  have hx : (fun i => (y i).2) = x ∘ g := funext fun i => congrArg Prod.snd (hg i)
  refine ⟨g,?_,?_⟩
  · rw [← hx]
    exact first.ordered _ trivial
  · intro j
    let z := f (fun i => (y i).2)
    let v := fun i => ((y i).1,z i)
    exact (indexed hn x z g y hg (second.act v) (second.perm v)
      (second.ordered _ trivial) j).trans (congrFun (congrArg f hx) j)

end Order

end UnitaryQFT.Preprocessing.Wired
