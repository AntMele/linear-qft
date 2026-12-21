import UnitaryQFT.Order.Scan

/-! The extra bit in the key puts the data before its requests. Equal addresses may have several headers, provided they all carry the same value. -/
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


abbrev Row (q : ℕ) (A : Type) := Word q × Bool × A
abbrev Rows (n q : ℕ) (A : Type) := Fin n → Row q A

def joinLines (a b : ℕ) : Read (Word a × Word b) (Word (a+b)) := fun j =>
  if h : j.val < b then .inr (.inr ⟨j.val,h⟩) else
    .inr (.inl ⟨j.val-b,by have := j.isLt; omega⟩)

theorem read_join (a b : ℕ) :
    Reads (joinLines a b) (fun z => joinWord z.1 z.2) := by
  rintro ⟨x,y⟩ j
  change Fin (a+b) at j
  by_cases h : j.val < b
  · simp only [joinLines,dif_pos h,Sum.elim_inr]
    change (joinWord x y).val.testBit j.val = y.val.testBit j.val
    rw [← join_low x y,Nat.testBit_mod_two_pow]
    simp [h]
  · simp only [joinLines,dif_neg h,Sum.elim_inr]
    change (joinWord x y).val.testBit j.val = x.val.testBit (j.val-b)
    rw [← join_high x y,Nat.testBit_div_two_pow,Nat.sub_add_cancel (by omega)]

def tag (z : Row q A) := joinWord z.1 (if z.2.1 then (1:Word 1) else 0)

def tagRead (q : ℕ) (A : Type) [Reg A] : Read (Row q A) (Word (q+1)) :=
  fun i => Sum.elim Sum.inl (fun j => .inr
    (Sum.elim Sum.inl (fun _ => Sum.inr (Sum.inl ())) j)) (joinLines q 1 i)

theorem read_tag (q : ℕ) (A : Type) [Reg A] : Reads (tagRead q A) tag := by
  intro z i
  change Fin (q+1) at i
  rw [tag]
  change atBit ((fun v : Word q × Word 1 => joinWord v.1 v.2)
    (z.1,if z.2.1 then 1 else 0)) i = _
  rw [read_join]
  by_cases h : i.val < 1
  · simp only [tagRead,joinLines,dif_pos h,Sum.elim_inr]
    change bit (if z.2.1 then (1:Word 1) else 0) i.val = z.2.1
    rw [show i.val = 0 by omega]
    cases z.2.1 <;> rfl
  · simp only [tagRead,joinLines,dif_neg h,Sum.elim_inr,Sum.elim_inl]
    rfl

omit [Reg A] [Fintype A] [DecidableEq A] in
theorem tag_val (x : Row q A) : (tag x).val = (x.1).val * 2 + if x.2.1 then 1 else 0 := by
  cases h : x.2.1 <;> simp [tag,h,show (1 : Word 1).val = 1 by rfl]

def Supplied (x : Rows n q A) (v : Word q → A) : Prop :=
  (∀ i, (x i).2.1 = false → (x i).2.2 = v (x i).1) ∧
  ∀ i, v (x i).1 ≠ zeros A → ∃ j, (x j).2.1 = false ∧ (x j).1 = (x i).1

omit [Fintype A] [DecidableEq A] in
theorem Supplied.reorder {x : Rows n q A} {v : Word q → A} (h : Supplied x v)
    (e : Equiv.Perm (Fin n)) : Supplied (x ∘ e) v := by
  refine ⟨fun i => h.1 (e i),fun i hi => ?_⟩
  obtain ⟨j,hj⟩ := h.2 (e i) hi
  exact ⟨e.symm j,by simpa using hj⟩

def skip (z : Row q A) := z.2.1

def agrees (x y : Row q A) := (!skip y) && decide (y.1 = x.1)

def lookupAt (x y : Row q A) : A := if agrees x y then y.2.2 else zeros A

def sweep (u : ℕ) (x : Rows n q A) (i : Fin n) :=
  lookupAt (x i) (scan skip u x i)

end Order

end UnitaryQFT.Preprocessing.Wired
