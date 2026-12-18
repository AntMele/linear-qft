import LinearQFT.Tables.Neighbors

/-!
The four components of the check graph use contiguous intervals of the
message and check registers. Offsets are computed with at most three
additions. Padding rows are handled by the initialization in gather.
-/

namespace LinearQFT.DecodeRAM
open Decoder Decoder.Graph Finset RAM RAM.Expr RAM.Cmd

def offset4 (x : Val) : Val :=
  .total .shift .four (.select (.reg .copy - .reg .shift) x 0)

def colAddress : Val := .reg .msg + offset4 (.size .h)
def checkAddress : Val :=
  .load .source (.reg .msg) (.reg .slot) + offset4 (.load .sourceRows 0 0)
def writeCol : Code := tab .col colAddress .slot .d checkAddress
def expand : Code := loop .copy .four (loop .msg .h writeCol)
def build : Code := expand ▷ populate

variable {m h t p d D : ℕ} {a : Mem} {l : Env} {G : Graph h t}
    {i : Fin h} {c : Fin 4} {j : Fin t}

structure Source (G : Graph h t) (a : Mem) : Prop where
  col : ∀ i : Fin h, HasSet (a .source i) (G.col i)
  height : a .sourceRows 0 0 = t

theorem offset4_spec {x : Val} {y : ℕ} (hc : l .copy = c)
    (hx : ∀ z, z < 4 → x.eval (shape m h p d D) a (Function.update l .shift z) = y)
    (hb : y*c.val ≤ limit m h p d D) :
    (offset4 x).eval (shape m h p d D) a l = y*c.val := by
  have hw : 4 ≤ limit m h p d D := by unfold limit; omega
  rw [offset4,eval]
  change min (∑ z ∈ range 4, _) (limit m h p d D) = _
  have he : ∑ z ∈ range 4, (if z < c.val then y else 0) = y*c.val := by
    rw [← sum_filter]
    have hset : (range 4).filter (· < c.val) = range c.val := by
      ext z; simp; omega
    rw [hset,sum_const,card_range,smul_eq_mul,mul_comm]
  conv_rhs => rw [← min_eq_left hb,← he]
  apply congrArg (fun x => min x (limit m h p d D))
  apply sum_congr rfl
  intro z hz
  have hz' := mem_range.mp hz
  rw [eval, hx z hz',eval_zero,eval_sub]
  simp only [eval, Function.update_self,Function.update_of_ne (show Var.copy ≠ Var.shift by decide),
    cap_eq,hc,min_eq_left (hz'.le.trans hw),min_eq_left (c.isLt.le.trans hw)]
  split_ifs <;> first | rfl | omega

theorem colAddress_spec (hc : l .copy = c) (hi : l .msg = i) :
    colAddress.eval (shape (4*h) h p d D) a l = (finProdFinEquiv (c,i)).val := by
  have hj : i.val + h*c.val ≤ limit (4*h) h p d D := by
    rw [← finProdFinEquiv_apply_val (c,i)]
    exact small _ ((finProdFinEquiv (c,i)).isLt.le.trans (le_max_left _ _))
  rw [colAddress,eval_add,offset4_spec (y := h) hc (by intros; rfl) (by omega)]
  have he : i.val ≤ limit (4*h) h p d D := by omega
  simp only [eval,hi,cap_eq,min_eq_left he,min_eq_left hj,finProdFinEquiv_apply_val]

theorem checkAddress_spec (hs : Source G a) (hr : G.Regular d)
    (hle : 4*t ≤ h) (hc : l .copy = c) (hi : l .msg = i)
    (k : Fin (G.col i).card) (hk : l .slot = k) :
    checkAddress.eval (shape (4*h) h p d D) a l =
      (slot hle c ((G.col i).orderEmbOfFin rfl k)).val := by
  let j := (G.col i).orderEmbOfFin rfl k
  have hj : j.val + t*c.val ≤ limit (4*h) h p d D := by
    change (slot hle c j).val ≤ _
    exact small _ ((slot hle c j).isLt.le.trans (le_max_right _ _))
  have hi' : i.val ≤ limit (4*h) h p d D := by unfold limit; omega
  have hk' : k.val ≤ limit (4*h) h p d D := by
    have hu := k.isLt.trans_le (hr i).le
    unfold limit; omega
  have hw : t ≤ limit (4*h) h p d D := by unfold limit; omega
  have hm : j.val ≤ limit (4*h) h p d D := by omega
  rw [checkAddress,eval_add,offset4_spec (y := t) hc _ (by omega)]
  · simp only [eval,hi,hk,cap_eq,min_eq_left hi',min_eq_left hk',hs.col i k]
    change min (min j.val _ + t*c.val) _ = j.val + t*c.val
    rw [min_eq_left hm,min_eq_left hj]
  intro z _
  simp only [eval,Nat.zero_min,hs.height,cap_eq,min_eq_left hw]

theorem mapped_order (hle : 4*t ≤ h) (c : Fin 4) (i : Fin h) :
    let f := fun k : Fin (G.col i).card => slot hle c ((G.col i).orderEmbOfFin rfl k)
    ∃ hcard : ((G.four hle).col (finProdFinEquiv (c,i))).card = (G.col i).card,
      f = ⇑(((G.four hle).col (finProdFinEquiv (c,i))).orderEmbOfFin hcard) := by
  rw [four_col]
  have hs : StrictMono (slot hle c) := by
    intro a b hab
    change a.val + t*c.val < b.val + t*c.val
    exact Nat.add_lt_add_right hab _
  refine ⟨card_image_of_injective _ hs.injective,orderEmbOfFin_unique _ ?_ ?_⟩
  · intro k; exact mem_image_of_mem _ (orderEmbOfFin_mem _ _ _)
  · exact hs.comp (orderEmbOfFin _ rfl).strictMono

end LinearQFT.DecodeRAM
