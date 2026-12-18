import LinearQFT.Classical.Stream

/-! The bit, parity and carry computations fit in the allotted word width. -/

namespace LinearQFT.DecodeRAM
open Decoder Finset RAM RAM.Expr RAM.Cmd
open scoped symmDiff

variable {m h p d D k : ℕ} {a : Mem} {G : Graph m h} {l : Env} {r : Registers m h}

theorem exclusive_spec {n : ℕ} {u v : Mask n} {i : Fin n} {x y : Val} {s : Shape Dim}
    (hs : 2 ≤ s.cap) (hx : x.eval s a l = if i ∈ u then 1 else 0)
    (hy : y.eval s a l = if i ∈ v then 1 else 0) :
    (exclusive x y).eval s a l = if i ∈ u ∆ v then 1 else 0 := by
  rw [exclusive,eval,eval_add,hx,hy]
  by_cases hu : i ∈ u <;> by_cases hv : i ∈ v <;>
    simp [mem_symmDiff,hu,hv] <;> omega

theorem needed_spec (ht : Tables G a) (hb : G.Bounded D)
    {v : Fin h → Word p} (hv : Words (a .syndrome) v)
    (hr : AtLayer a k r) (hc : ∀ j, r.carry j ≤ D) (hk : k < p)
    (hl : l .layer = k) {j : Fin h} (hj : l .check = j) :
    needed.eval (shape m h p d D) a l =
      if j ∈ G.streamInput v k r.carry r.last then 1 else 0 := by
  have hw : 2 ≤ limit m h p d D := by unfold limit; omega
  have hh : j.val ≤ limit m h p d D := small _ (j.isLt.le.trans (le_max_right _ _))
  have hd : D ≤ limit m h p d D := by unfold limit; omega
  have hp : k ≤ limit m h p d D := by unfold limit; omega
  rw [Graph.streamInput,symmDiff_assoc]
  apply exclusive_spec hw
  · have hm : digit (v j).val k ≤ limit m h p d D := (digit_lt _ _).le.trans hw
    simp only [eval,cap_eq,hl,hj,min_eq_left hp,min_eq_left hh,hv k hk j,min_eq_left hm]
    simp [mem_plane,bit,digit_if]
  apply exclusive_spec hw
  · simp only [eval,cap_eq,hj,Nat.zero_min,min_eq_left hh,hr.carry j,
      min_eq_left ((hc j).trans hd),mem_oddMask]
    split <;> omega
  · rw [eval, hits_spec ht hb hr.last hj]
    simp only [G.mem_syndrome]
    split <;> omega

theorem nextBit_spec {b u : Mask m} (hg : HasMask (a .guess 0) b)
    (hu : HasMask (a .last 0) u) {i : Fin m} (hi : l .msg = i) :
    nextBit.eval (shape m h p d D) a l = if i ∈ b ∆ u then 1 else 0 := by
  have hw : 2 ≤ limit m h p d D := by unfold limit; omega
  have hh : i.val ≤ limit m h p d D := small _ (i.isLt.le.trans (le_max_left _ _))
  apply exclusive_spec hw
  · simp only [eval,cap_eq,hi,Nat.zero_min,min_eq_left hh]
    exact loadMask hg _ (by omega)
  · simp only [eval,cap_eq,hi,Nat.zero_min,min_eq_left hh]
    exact loadMask hu _ (by omega)

theorem carry_spec (ht : Tables G a) (hb : G.Bounded D)
    {b : Mask m} (hu : HasMask (a .last 0) b)
    {c : Fin h → ℕ} (hr : ∀ j : Fin h, a .carry 0 j = c j)
    (hc : ∀ j, c j ≤ D) {j : Fin h} (hj : l .check = j) :
    updateCarry.eval (shape m h p d D) a l = G.nextCarry c b j := by
  have hh : j.val ≤ limit m h p d D := small _ (j.isLt.le.trans (le_max_right _ _))
  have hd : D ≤ limit m h p d D := by unfold limit; omega
  have hs : (b ∩ G.row j).card ≤ D := (card_le_card inter_subset_right).trans (hb j)
  have he : c j + (b ∩ G.row j).card ≤ limit m h p d D := by
    have := hc j
    unfold limit
    omega
  rw [updateCarry,eval,eval_add,hits_spec ht hb hu hj]
  simp only [eval,cap_eq,hj,Nat.zero_min,min_eq_left hh,hr j,
    min_eq_left ((hc j).trans hd),min_eq_left he,Graph.nextCarry]

end LinearQFT.DecodeRAM
