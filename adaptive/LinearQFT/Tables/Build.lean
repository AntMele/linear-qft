import LinearQFT.Tables.Four

/-! The table builder starts with the neighbor lists of the source
graph. There is no assumption about the initial contents of scratch RAM. -/

namespace LinearQFT.DecodeRAM
open Decoder Decoder.Graph Finset RAM RAM.Expr RAM.Cmd

variable {h t p d D : ℕ} {a : Mem} {l : Env} {G : Graph h t}
    {i : Fin h} {c : Fin 4} {j : Fin t}

theorem stored_index {n m : ℕ} {u : Mask m} (x : ℕ → ℕ) (he : u.card = n)
    (hx : ∀ i : Fin n, x i = (u.orderEmbOfFin he i).val) : HasSet x u := by
  subst n
  exact hx

theorem writeCol_spec (hs : Source G a) (hr : G.Regular d)
    (hle : 4*t ≤ h) (hc : l .copy = c) (hi : l .msg = i) :
    let b := writeCol.exec (shape (4*h) h p d D) l a
    let j := finProdFinEquiv (c,i)
    Source G b ∧ (∀ r : Fin (4*h), r.val < j.val → b .col r = a .col r) ∧
      HasSet (b .col j) ((G.four hle).col j) := by
  have he := colAddress_spec (a := a) (p := p) (d := d) (D := D) hc hi
  unfold writeCol
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [tab_frame (by decide : Bank.source ≠ Bank.col)]
    exact hs.col
  · rw [tab_frame (by decide : Bank.sourceRows ≠ Bank.col)]
    exact hs.height
  · intro r hh
    exact tab_row (fun e => hh.ne (e.trans he))
  obtain ⟨hcard,horder⟩ := mapped_order (G := G) hle c i
  apply stored_index _ hcard
  intro k
  rw [← horder,tab_value he (show k.val < d from k.isLt.trans_le (hr i).le)]
  exact checkAddress_spec hs hr hle (by simp [hc]) (by simp [hi]) k (Function.update_self _ _ _)

def progress (G : Graph h t) (hle : 4*t ≤ h) (r : ℕ) (a : Mem) :=
  Source G a ∧ ∀ j : Fin (4*h), j.val < r → HasSet (a .col j) ((G.four hle).col j)

theorem expand_spec (hs : Source G a) (hr : G.Regular d) (hle : 4*t ≤ h) (l : Env) :
    Columns (G.four hle) (expand.exec (shape (4*h) h p d D) l a) := by
  let s := shape (4*h) h p d D
  let I := fun k b => progress G hle (h*k) b
  have he : I (s.extent .four) (expand.exec s l a) := by
    unfold expand
    apply loop_spec I (by simp [I,progress,hs])
    intro k b hk hi
    let c : Fin 4 := ⟨k,hk⟩
    let J := fun j e => progress G hle (j+h*k) e
    have hh : h*(k+1) = h + h*k := by ring
    dsimp only [I]
    rw [hh]
    apply loop_spec J (by simpa [J,I] using hi)
    intro z f hz hf
    let i : Fin h := ⟨z,hz⟩
    let e := Function.update (Function.update l .copy k) .msg z
    have hu := writeCol_spec (p := p) (D := D) hf.1 hr hle
      (l := e) (c := c) (by simp [e,c]) (i := i) (Function.update_self _ _ _)
    refine ⟨hu.1,fun j hj => ?_⟩
    by_cases hlt : j.val < z+h*k
    · rw [hu.2.1 j hlt]
      exact hf.2 _ hlt
    · have hje : j = finProdFinEquiv (c,i) := Fin.ext
        (show j.val = z+h*k by omega)
      rw [hje]
      exact hu.2.2
  intro j
  apply he.2
  change j.val < h*4
  exact j.isLt.trans_le (mul_comm 4 h).le

theorem build_spec (hs : Source G a) (hr : G.Regular d) (hb : G.Bounded D)
    (hle : 4*t ≤ h) (l : Env) :
    Tables (G.four hle) (build.exec (shape (4*h) h p d D) l a) := by
  exact populate_spec (expand_spec hs hr hle l) (G.four_regular hle hr) (G.four_bounded hle hb) l

end LinearQFT.DecodeRAM
