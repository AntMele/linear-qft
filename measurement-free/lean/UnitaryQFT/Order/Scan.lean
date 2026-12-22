import UnitaryQFT.Order.Route

/-! To answer repeated requests we pass each header to the following rows. After j steps a row sees the last header in a window of length 2^j ending at that row. -/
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


def prior (i : Fin n) (k : ℕ) : Fin n :=
  ⟨i.val-k,(Nat.sub_le _ _).trans_lt i.isLt⟩

def spread (skip : A → Bool) (k : ℕ) (x : Fin n → A) (i : Fin n) :=
  if skip (x i) then x (prior i k) else x i

def scan (skip : A → Bool) : ℕ → (Fin n → A) → Fin n → A
  | 0 => id
  | t+1 => fun x => spread skip (2^t) (scan skip t x)

variable {skip : A → Bool} {v : Read A Bool}

@[inline] def spreadCode (e : Pos A ≃ Fin a) (h : Reads v skip) (n k : ℕ) :
    Code (spread (n:=n) skip k) (n*(19000*(a+1))) := by
  let c (i : Fin n) := Code.read (r:=fun j => Sum.inr (i,j))
    (f:=fun x : Fin n → A => x i) (fun _ _ => rfl) e
  let z (i : Fin n) := Code.read (f:=fun x : Fin n → A => skip (x i))
    (r:=fun j => Sum.elim Sum.inl (fun p => Sum.inr (i,p)) (v j))
    (h.comp (reads_item i A)) boolOrder
  refine (gather (Index.fin n) e (v:=fun i x => spread skip k x i)
    (fun i => selectBy e (z i) (c (prior i k)) (c i))).weaken ?_
  simp only [Index.fin];ring_nf;omega

@[inline] def scanCode (e : Pos A ≃ Fin a) (h : Reads v skip) (n u : ℕ) :
    Code (scan (n:=n) skip u) (n*(u+1)*(19001*(a+1))) := by
  induction u with
  | zero =>
    exact (shuffle e (id : Fin n → Fin n)).weaken (by ring_nf;omega)
  | succ u ih =>
    exact (ih.thenDo (arr e _) (spreadCode e h n (2^u))).weaken (by ring_nf;omega)

def Within (skip : A → Bool) (x : Fin n → A) (i : Fin n) (d : ℕ) (j : Fin n) :=
  j.val ≤ i.val ∧ i.val < j.val+d ∧ skip (x j) = false

def Latest (skip : A → Bool) (x : Fin n → A) (i : Fin n) (d : ℕ) (z : A) :=
  (skip z = false → ∃ j, Within skip x i d j ∧ z = x j ∧ ∀ l, Within skip x i d l → l ≤ j) ∧
  ∀ j, Within skip x i d j → skip z = false

omit [Reg A] [Fintype A] [DecidableEq A] in
theorem latest_step {x y : Fin n → A} (h : ∀ i, Latest skip x i k (y i)) (i : Fin n) :
    Latest skip x i (k+k) (spread skip k y i) := by
  let a := prior i k
  have ha : a.val = i.val-k := rfl
  by_cases hh : skip (y i) = false
  · rw [spread,if_neg (by simp [hh])]
    obtain ⟨j,⟨hj,hk,hz⟩,he,hmax⟩ := (h i).1 hh
    refine ⟨fun _ => ⟨j,⟨hj,by omega,hz⟩,he,?_⟩,fun _ _ => hh⟩
    rintro l ⟨hl,_,hy⟩
    by_cases hlt : i.val < l.val+k
    · exact hmax l ⟨hl,hlt,hy⟩
    · exact show l.val ≤ j.val by omega
  · rw [spread,if_pos (Bool.eq_true_of_not_eq_false hh)]
    have prev {l : Fin n} (hl : Within skip x i (k+k) l) : Within skip x a k l := by
      obtain ⟨hl,hd,hz⟩ := hl
      have hno : ¬ i.val < l.val+k := fun ht => hh ((h i).2 l ⟨hl,ht,hz⟩)
      exact ⟨by omega,by omega,hz⟩
    refine ⟨fun ht => ?_,fun j hj => (h a).2 j (prev hj)⟩
    obtain ⟨j,⟨hj,hk,hz⟩,he,hmax⟩ := (h a).1 ht
    exact ⟨j,⟨by omega,by omega,hz⟩,he,fun l hl => hmax l (prev hl)⟩

omit [Reg A] [Fintype A] [DecidableEq A] in
theorem latest (skip : A → Bool) (u : ℕ) (x : Fin n → A) (i : Fin n) :
    Latest skip x i (2^u) (scan skip u x i) := by
  induction u generalizing i with
  | zero =>
    rw [pow_zero]
    change Latest skip x i 1 (x i)
    constructor
    · intro hi
      exact ⟨i,⟨le_rfl,by omega,hi⟩,rfl,fun _ h => h.1⟩
    · rintro j ⟨hj,hk,h⟩
      rwa [show i = j from Fin.ext (by omega)]
  | succ u ih =>
    rw [pow_succ,mul_two]
    exact latest_step ih i

end Order

end UnitaryQFT.Preprocessing.Wired
