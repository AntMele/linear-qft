import LinearQFT.Tables.Scatter

/-! Scatter along the d edges of a column. -/

namespace LinearQFT.DecodeRAM
open Decoder Finset RAM RAM.Expr RAM.Cmd

variable {m n h p d D : ℕ} {a : Mem} {l : Env} {values lens : Bank}
    {S : Fin n → Mask m} {i : Fin m} {j : Fin n} {G : Graph m h}

def Columns (G : Graph m h) (a : Mem) := ∀ i : Fin m, HasSet (a .col i) (G.col i)

def columnScan (body : Code) :=
  loop .edge .d (.localReg .check (.load .col (.reg .msg) (.reg .edge)) body)

theorem columnScan_spec (ht : Columns G a) (hr : G.Regular d)
    (hi : l .msg = i) (hs : Stored a values lens S) (ho : Ordered S i)
    (hne : Bank.col ≠ values ∧ Bank.col ≠ lens)
    (T : Fin h → Mask n) (body : Code)
    (step : ∀ (j : Fin h) (R : Fin n → Mask m) (b : Mem) (e : Env),
      Other values lens a b → Stored b values lens R → Ordered R i →
      e .msg = i → e .check = j →
      let c := body.exec (shape m h p d D) e b
      Other values lens b c ∧ Stored c values lens (send R i (T j))) :
    let b := (columnScan body).exec (shape m h p d D) l a
    Other values lens a b ∧ Stored b values lens (send S i ((G.col i).biUnion T)) := by
  let s := shape m h p d D
  let R := fun t => send S i ((scan (G.col i) t).biUnion T)
  let I := fun t b => Other values lens a b ∧ Stored b values lens (R t)
  have he : I (s.extent .d) ((columnScan body).exec s l a) := by
    unfold columnScan
    apply loop_spec I
    · simpa [I,R,scan_zero] using And.intro (Other.refl values lens a) hs
    intro k b hkd hI
    have hk : k < (G.col i).card := by rw [hr i]; exact hkd
    let j := (G.col i).orderEmbOfFin rfl ⟨k,hk⟩
    let f := Function.update l .edge k
    let e := Function.update f .check j.val
    have hfm : f .msg = i := by simp [f, hi]
    have hev : (load .col (.reg .msg) (.reg .edge) : Val).eval s b f = j := by
      have hm : i.val ≤ limit m h p d D := small _ (i.isLt.le.trans (le_max_left _ _))
      have hh : j.val ≤ limit m h p d D := small _ (j.isLt.le.trans (le_max_right _ _))
      have hd : k ≤ limit m h p d D := by
        have hkd' : k < d := hkd
        unfold limit; omega
      simp only [eval,s,cap_eq,hfm,show f .edge = k from Function.update_self _ _ _,
        min_eq_left hd,min_eq_left hm,hI.1 _ hne.1 hne.2]
      rw [ht i ⟨k,hk⟩]; exact min_eq_left hh
    have ha := step j (R k) b e hI.1 hI.2 (ho.send _)
      (by simp [e,hfm]) (Function.update_self _ _ _)
    change I (k+1) (exec s f b (.localReg .check _ body))
    rw [exec,hev]
    have hr' : R (k+1) = send (R k) i (T j) := by
      have hunion : (scan (G.col i) (k+1)).biUnion T = (scan (G.col i) k).biUnion T ∪ T j := by
        ext z
        simp only [scan_step _ hk,mem_biUnion,mem_union,mem_singleton,j]
        grind
      simp only [R,hunion,send_union]
    exact ⟨hI.1.trans ha.1,by rw [hr']; exact ha.2⟩
  simpa only [s, size_eq, size, I, R, scan_end _ (hr i).le] using he

def addRow : Code := .localReg .pivot (.reg .check) (push .row .rowLen)

def rows : Code := gather .rowLen .h (columnScan addRow)

theorem rows_spec (ht : Columns G a) (hr : G.Regular d) (l : Env) :
    let b := rows.exec (shape m h p d D) l a
    Other .row .rowLen a b ∧ Stored b .row .rowLen G.row := by
  apply gather_spec (m := m) (n := h) (shape m h p d D) rfl .h rfl G.row G.col
    (fun i j => (G.mem_row i j).symm) a l (columnScan addRow)
  intro i b hf hs
  have ht' : Columns G b := by unfold Columns; rw [hf .col (by decide) (by decide)]; exact ht
  have he := columnScan_spec (p := p) (D := D) ht' hr
    (l := Function.update l .msg i.val) (i := i) (Function.update_self _ _ _) hs
    (before_ordered _ i) (by decide) (fun j => {j}) addRow
  simp only [biUnion_singleton_eq_self] at he
  apply he
  intro j R c e _ hR ho hi hj
  have hh : j.val ≤ limit m h p d D := small _ (j.isLt.le.trans (le_max_right _ _))
  simp only [addRow,exec,eval,hj,cap_eq,min_eq_left hh,send_one]
  exact push_specification hR (le_max_right _ _) (by decide)
    (Function.update_self _ _ _) (by simp [hi]) (ho j)

end LinearQFT.DecodeRAM
