import UnitaryQFT.BitPlans.Compare
import UnitaryQFT.BitPlans.Gather

/-! Print a sum of word projections by assigning the same destination to each summand. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace BitPlans

variable {A B D I : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [Fintype I] [DecidableEq I]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {a b d n m k s : ℕ} {f : A → B} {g : A → D} {h : B → D}

namespace Code

def single (s : ℕ) : Pos (Unit → Word s) ≃ Fin s :=
  (Equiv.prodComm Unit (Fin s)).trans (Equiv.prodPUnit _)

@[inline] def sumRead (i : Index I) {v : I → A → Word s} {r : I → Read A (Word s)}
    (h : ∀ j, Reads (r j) (v j)) :
    Code (fun x => ∑ j, v j x) (i.count*(133*s+1)+7*s) := by
  let c : Code (fun x (_ : Unit) => ∑ j, v j x) (i.count*(133*s+1)) :=
    ⟨distribute s i (fun _ => ()) r,by
      convert distribute_has i (fun _ => ()) h using 1,distribute_cost _ _ _ _⟩
  exact (c.map (r:=fun j => .inr ((),j)) (h:=fun x => x ()) (by intro x j; rfl) (single s) (wordOrder s)).weaken (m:=i.count*(133*s+1)+7*s) (by omega)

def addition (s : ℕ) :
    Code (fun x : Word s × Word s => x.1+x.2) (275*s+2) := by
  let v : Fin 2 → (Word s × Word s) → Word s := ![Prod.fst,Prod.snd]
  let r : Fin 2 → Read (Word s × Word s) (Word s) := ![fun j => .inr (.inl j),fun j => .inr (.inr j)]
  have hr : ∀ j, Reads (r j) (v j) := by
    intro j; fin_cases j <;> intro x k <;> rfl
  refine ((sumRead (Index.fin 2) hr).same (v:=fun x => x.1+x.2)
    (by intro x; rw [Fin.sum_univ_two]; rfl)).weaken ?_
  simp only [Index.fin]
  omega

variable {u v : A → Word s}

@[inline] def plus (p : Code u n) (q : Code v m) :
    Code (fun x => u x+v x) (n+m+277*s+2) :=
  ((p.both q).thenDo (joinOrder (wordOrder s) (wordOrder s)) (addition s)).weaken (by omega)

def constant (A : Type) [Reg A] [Fintype A] [DecidableEq A] (s y : ℕ) :
    Code (fun _ : A => (y : Word s)) (6*s) :=
  read (r:=fun j => Sum.inl (y.testBit (j:Fin s).val)) (fun _ j => bit_cast _ j.isLt)
    (wordOrder s)

def liftWidth (n s : ℕ) : Code (fun x : Word n => (x.val : Word s)) (6*s) := by
  let r : Read (Word n) (Word s) := fun j =>
    if h : (j:Fin s).val < n then .inr ⟨j.val,h⟩ else .inl false
  apply read (r:=r) _ (wordOrder s)
  intro x j
  change Fin s at j
  rw [at_word,bit_cast _ j.isLt]
  by_cases hj : j.val < n
  · rw [show r j = .inr ⟨j.val,hj⟩ from dif_pos hj]; rfl
  · rw [show r j = .inl false from dif_neg hj]
    exact Nat.testBit_lt_two_pow ((ZMod.val_lt x).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))

end Code

end BitPlans

end UnitaryQFT.Preprocessing.Wired
