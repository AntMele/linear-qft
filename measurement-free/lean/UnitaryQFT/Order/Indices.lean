import UnitaryQFT.Order.Sort

/-! Give each row an address before sorting. Sorting the answers by this address restores the source order even when keys repeat. -/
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


def label (u : ℕ) (x : Fin n → A) (i : Fin n) : Word u × A := (i.val,x i)

@[inline] def labelCode (e : Pos A ≃ Fin a) (n u : ℕ) :
    Code (label (A:=A) (n:=n) u) (6*(n*(u+a))) := by
  let v : Read (Fin n → A) (Fin n → Word u × A) := fun j =>
    Sum.elim (fun p : Fin u => .inl (j.1.val.testBit p.val)) (fun p => .inr (j.1,p)) j.2
  refine read (r:=v) ?_ (arr (joinOrder (wordOrder u) e) n)
  rintro x ⟨i,p|p⟩
  · exact bit_cast i.val p.isLt
  · rfl

theorem mono_perm (e : Equiv.Perm (Fin n)) (h : Monotone e) (j : Fin n) :
    e j = j := by
  obtain _|n := n
  · exact Fin.elim0 j
  have he := h.strictMono_of_injective e.injective
  have hl (i : Fin (n+1)) : i ≤ e i := by
    induction i using Fin.induction with
    | zero => exact Fin.zero_le _
    | succ i ih =>
      have hh := he (Fin.castSucc_lt_succ i)
      exact show (i.castSucc).val < (e i.succ).val from lt_of_le_of_lt ih hh
  have hu (i : Fin (n+1)) : e i ≤ i := by
    induction i using Fin.reverseInduction with
    | last => exact Fin.le_last _
    | cast i ih =>
      have hh := he (Fin.castSucc_lt_succ i)
      exact Nat.le_of_lt_succ (show (e i.castSucc).val < i.succ.val from lt_of_lt_of_le hh ih)
  exact le_antisymm (hu j) (hl j)

omit [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B] in
theorem indexed (hn : n = 2^u) (x : Fin n → A) (z : Fin n → B)
    (e : Equiv.Perm (Fin n)) (y : Fin n → Word u × A)
    (he : ∀ i, y i = label u x (e i)) (v : Fin n → Word u × B)
    (hp : Permutes (fun i => ((y i).1,z i)) v)
    (hv : Monotone (countKey Prod.fst v)) (j : Fin n) :
    (v (e j)).2 = z j := by
  obtain ⟨f,hf⟩ := hp
  have hm : Monotone (f.trans e) := by
    intro i l il
    have hj (i : Fin n) : countKey Prod.fst v i = (e (f i)).val := by
      unfold countKey
      simp only [hf,he,label]
      exact ZMod.val_natCast_of_lt (by rw [← hn];exact (e (f i)).isLt)
    exact show (e (f i)).val ≤ (e (f l)).val from
      (hj i).symm.le.trans ((hv il).trans (hj l).le)
  have heq : f (e j) = j := e.injective (mono_perm _ hm (e j))
  rw [hf,heq]

end Order

end UnitaryQFT.Preprocessing.Wired
