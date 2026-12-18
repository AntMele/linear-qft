import LinearQFT.Classical.Toggle

/-! Popping and pushing preserve the array representation of the worklist. -/

namespace LinearQFT.DecodeRAM
open Decoder Finset RAM RAM.Expr RAM.Cmd

variable {m h p d D : ℕ} {a : Mem} {G : Graph m h}

theorem split_stack {w : ℕ} {i : Fin m} {t : List (Fin m)} {x : ℕ → ℕ}
    (h : HasList x (i :: t) (w - (i :: t).length)) (hf : (i :: t).length ≤ w) :
    x (w - (i :: t).length) = i.val ∧ HasList x t (w - t.length) := by
  constructor
  · simpa using h 0 (by simp)
  intro k hk
  have he : w - t.length + k = w - (i :: t).length + (k+1) := by
    simp only [List.length_cons] at *
    omega
  rw [he]
  simpa using h (k+1) (by simpa)

theorem push_stack {w : ℕ} {u t : List (Fin m)} {x y : ℕ → ℕ}
    (hx : HasList x t (w - t.length)) (hy : HasList y u)
    (hf : (u ++ t).length ≤ w) :
    HasList (patch x (w - (u ++ t).length) u.length y) (u ++ t) (w - (u ++ t).length) := by
  intro k hk
  have hank : k < u.length + t.length := by simpa using hk
  simp only [List.length_append] at *
  unfold patch
  by_cases hu : k < u.length
  · rw [if_pos (by omega), add_tsub_cancel_left, List.getElem_append_left hu]
    simpa using hy k hu
  · rw [if_neg (by omega), List.getElem_append_right (by omega)]
    have he : w - (u.length + t.length) + k = w - t.length + (k - u.length) := by omega
    rw [he]
    exact hx _ (by omega)

theorem push_spec (ht : Tables G a) (hr : G.Regular d) (hb : G.Bounded D)
    {i : Fin m} {t : List (Fin m)}
    (hs : HasList (a .stack 0) t (limit m h p d D - t.length))
    (hf : (G.affected i).card + t.length ≤ limit m h p d D)
    (l : Env) (hi : l .head = i) (hl : l .tail = t.length) :
    let s := shape m h p d D
    let b := pushAdjacent.exec s l a
    let u := (G.affected i).sort (· ≤ ·) ++ t
    (∀ k, k ≠ .depth → k ≠ .stack → b k = a k) ∧ b .depth 0 0 = u.length ∧
      HasList (b .stack 0) u (s.cap - u.length) := by
  have hw : i.val ≤ limit m h p d D := small _ (i.isLt.le.trans (le_max_left _ _))
  have hd := G.affected_bound hr hb i
  have ha := show (G.affected i).card ≤ limit m h p d D by omega
  have hl' : t.length ≤ limit m h p d D := by omega
  have hf' : t.length + (G.affected i).card ≤ limit m h p d D := by omega
  have hnot : Var.head ≠ Var.slot := by decide
  simp only [pushAdjacent, exec, eval, cap_eq, size_eq, size, hi, hl,
    Function.update_of_ne hnot, Function.update_self, Nat.zero_min,
    min_eq_left hw, min_eq_left hl', ht.adjLen i, min_eq_left ha, min_eq_left hf',
    write_here, write_other (b := Bank.depth) (b' := .adjLen) _ _ _ (by decide),
    write_other (b := Bank.depth) (b' := .stack) _ _ _ (by decide),
    write_other (b := Bank.depth) (b' := .adjacent) _ _ _ (by decide), min_eq_left hd,
    List.length_append, length_sort]
  refine ⟨?_,?_,?_⟩
  · intro k hd' hs'; simp [write, hd', hs']
  · simp [write, add_comm]
  have hstored := (hasSet_iff _ _).mp (ht.adjacent i)
  let u := (G.affected i).sort (· ≤ ·)
  have he : u.length = (G.affected i).card := length_sort _
  have hx : HasList (fun j => min (a .adjacent i (min j (limit m h p d D))) (limit m h p d D)) u := by
    intro k hk
    have hk' : k ≤ limit m h p d D := by omega
    have hj : u[k].val ≤ limit m h p d D :=
      small _ (u[k].isLt.le.trans (le_max_left _ _))
    simp only [zero_add, min_eq_left hk']
    rw [show a .adjacent i.val k = u[k].val by simpa [u] using hstored k hk, min_eq_left hj]
  have hu : (u ++ t).length ≤ limit m h p d D := by simpa [u] using hf
  simpa only [u, List.length_append, length_sort, add_comm t.length] using push_stack hs hx hu

end LinearQFT.DecodeRAM
