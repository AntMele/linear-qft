import LinearQFT.Classical.Binary

/-! Counting set bits using only reads at positions in an adjacency list. -/

namespace LinearQFT.DecodeRAM
open Decoder Finset RAM RAM.Expr

variable {m h p d D : ℕ} {a : Mem} {G : Graph m h}

theorem count_part (u v : Mask m) (x : ℕ → ℕ)
    (hx : ∀ i : Fin v.card, x i = if v.orderEmbOfFin rfl i ∈ u then 1 else 0) :
    ∑ i ∈ range v.card, x i = (u ∩ v).card := by
  rw [← Fin.sum_univ_eq_sum_range, inter_comm, card_inter_as_sum,
    ← sum_coe_sort v, ← (v.orderIsoOfFin rfl).toEquiv.sum_comp]
  exact sum_congr rfl fun i _ => hx i

theorem count_full (u : Mask m) (x : ℕ → ℕ)
    (hx : ∀ i : Fin m, x i = if i ∈ u then 1 else 0) :
    ∑ i ∈ range m, x i = u.card := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp [hx]

theorem count_padded (u v : Mask m) (x : ℕ → ℕ) {N : ℕ} (hN : v.card ≤ N)
    (hx : ∀ i : Fin v.card, x i = if v.orderEmbOfFin rfl i ∈ u then 1 else 0)
    (hz : ∀ i, v.card ≤ i → i < N → x i = 0) :
    ∑ i ∈ range N, x i = (u ∩ v).card := by
  rw [← sum_range_add_sum_Ico x hN, count_part _ _ _ hx]
  exact Nat.add_eq_left.mpr (sum_eq_zero fun i hi => hz i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)

theorem loadMask {u : Mask m} {x : ℕ → ℕ} (hh : HasMask x u) (i : Fin m)
    {w : ℕ} (hw : 1 ≤ w) :
    min (x i) w = if i ∈ u then 1 else 0 := by
  rw [hh i]
  split <;> omega

theorem votes_spec (l : Env) (ht : Tables G a) (hr : G.Regular d)
    {U : Mask h} (hu : HasMask (a .unsat 0) U) {i : Fin m} (hi : l .head = i) :
    votes.eval (shape m h p d D) a l = G.votes U i := by
  let w := limit m h p d D
  have hm : m ≤ w := by unfold w limit; omega
  have hh : h ≤ w := by unfold w limit; omega
  have hl : 1 ≤ w := by unfold w limit; omega
  have hd : d ≤ w := by unfold w limit; omega
  have hcard : (U ∩ G.col i).card ≤ w :=
    (card_le_card inter_subset_right).trans ((hr i).le.trans hd)
  simp only [votes, Graph.votes, eval, cap_eq, size_eq, size, Function.update_self,
    Function.update_of_ne (show Var.head ≠ Var.edge by decide), hi, Nat.zero_min]
  rw [← min_eq_left hcard]
  congr 1
  conv_lhs => arg 1; rw [← hr i]
  apply count_part
  intro j
  have hj : j.val < d := (hr i) ▸ j.isLt
  have hk := ((G.col i).orderEmbOfFin rfl j).isLt
  rw [min_eq_left (i.isLt.le.trans hm), min_eq_left (hj.le.trans hd),
    ht.col i j, min_eq_left (hk.le.trans hh)]
  exact loadMask hu _ hl

theorem residual_spec {u : Mask h} (hs : HasMask (a .unsat 0) u) (l : Env) :
    (total .check .h (.load .unsat 0 (.reg .check)) : Val).eval (shape m h p d D) a l =
      u.card := by
  have hh : h ≤ limit m h p d D := by unfold limit; omega
  have hu : u.card ≤ h := by simpa using card_le_univ u
  rw [eval, ← min_eq_left (hu.trans hh)]
  congr 1
  refine count_full u _ ?_
  intro j
  simp only [eval, Function.update_self, cap_eq, Nat.zero_min, min_eq_left (j.isLt.le.trans hh)]
  exact loadMask hs _ (by unfold limit; omega)

end LinearQFT.DecodeRAM
