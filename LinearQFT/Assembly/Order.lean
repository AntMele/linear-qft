import LinearQFT.Assembly.Network
import LinearQFT.Circuit.Syndrome

/-! Address order for resets and one-bit measurements. -/

namespace LinearQFT.Assembly
open Circuit Resource Factory

variable {I J : Type} [Fintype I] [Fintype J] {l : List I} {r : List J}

def bothLists (l : List I) (r : List J) : List (I ⊕ J) :=
  l.map Sum.inl ++ r.map Sum.inr

theorem Lists.sum (hl : Lists l) (hr : Lists r) : Lists (bothLists l r) := by
  constructor
  · rw [bothLists,List.nodup_append]
    refine ⟨hl.1.map Sum.inl_injective,hr.1.map Sum.inr_injective,?_⟩
    simp
  · rintro (i|j) <;> simp [bothLists,hl.2,hr.2]

theorem Lists.prod (hl : Lists l) (hr : Lists r) : Lists (l ×ˢ r) :=
  ⟨hl.1.product hr.1,by rintro ⟨i,j⟩; simp [hl.2,hr.2]⟩

theorem Lists.swap (hl : Lists l) (hr : Lists r) : Lists ((l ×ˢ r).map Prod.swap) :=
  ⟨(hl.prod hr).1.map Prod.swap_injective,by
    rintro ⟨i,j⟩
    exact List.mem_map.mpr ⟨(j,i),List.mem_product.mpr ⟨hl.2 _,hr.2 _⟩,rfl⟩⟩

def pairOrder (p : ℕ) : List (Pos (Pair p)) :=
  bothLists (List.finRange p) (List.finRange p)

def groupOrder (p m : ℕ) : List (Pos (Wires p m)) :=
  (List.finRange m) ×ˢ pairOrder p

def readOrder (p m : ℕ) : List (Pos (Wires p m)) :=
  (pairOrder p ×ˢ List.finRange m).map Prod.swap

def checkOrder (p h : ℕ) : List (Pos (Checks p h)) :=
  bothLists (groupOrder p h) (groupOrder p h)

theorem Lists.pair (p : ℕ) : Lists (pairOrder p) := (fin p).sum (fin p)
theorem Lists.group (p m : ℕ) : Lists (groupOrder p m) := (fin m).prod (pair p)
theorem Lists.read (p m : ℕ) : Lists (readOrder p m) := (pair p).swap (fin m)
theorem Lists.checks (p h : ℕ) : Lists (checkOrder p h) := (group p h).sum (group p h)

theorem fin_order (p : ℕ) :
    (List.finRange p).Pairwise (fun i j => i.val ≤ j.val) := by
  rw [List.pairwise_iff_get]
  rintro ⟨i,hi⟩ ⟨j,hj⟩ hij
  rw [List.get_finRange,List.get_finRange]
  exact Nat.le_of_lt hij

theorem pair_order (p : ℕ) :
    (pairOrder p).Pairwise (fun i j =>
      Sum.elim (fun _ : Fin p => 0) Fin.val i ≤ Sum.elim (fun _ : Fin p => 0) Fin.val j) := by
  rw [pairOrder,bothLists,List.pairwise_append,List.pairwise_map,List.pairwise_map]
  refine ⟨?_,fin_order p,?_⟩
  · exact (fin_order p).imp (fun _ => le_rfl)
  · rintro _ hi _ _
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
    exact Nat.zero_le _

theorem read_order (p m : ℕ) (f : Pos (Pair p) → ℕ)
    (hf : (pairOrder p).Pairwise fun i j => f i ≤ f j) :
    (readOrder p m).Pairwise (fun i j : Fin m × Pos (Pair p) => f i.2 ≤ f j.2) := by
  rw [readOrder,List.pairwise_map]
  change ((pairOrder p).flatMap (fun i => (List.finRange m).map (Prod.mk i))).Pairwise _
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map]
    exact (fin_order m).imp (fun _ => le_rfl)
  · refine hf.imp ?_
    rintro i j h x hx y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact h

end LinearQFT.Assembly
