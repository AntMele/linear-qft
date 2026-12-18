import LinearQFT.Tables.Columns

/-!
For each source i and incident check j, send i to each message in row j.
The resulting lists are precisely those pushed by the binary decoder.
-/

namespace LinearQFT.DecodeRAM
open Decoder Finset RAM RAM.Expr RAM.Cmd

variable {m h p d D : ℕ} {a b : Mem} {l : Env} {S : Fin m → Mask m}
    {i : Fin m} {j : Fin h} {G : Graph m h}

def rowScan : Code :=
  .loop .slot .D (.branch (.load .rowLen 0 (.reg .check) - .reg .slot)
    (.localReg .pivot (.load .row (.reg .check) (.reg .slot)) (push .adjacent .adjLen)) .idle)

def near : Code := gather .adjLen .m (columnScan rowScan)

def populate : Code := rows ▷ near

theorem keep_rows (hf : Other .adjacent .adjLen a b) (hs : Stored a .row .rowLen G.row) :
    Stored b .row .rowLen G.row := by
  constructor
  · rw [hf .row (by decide) (by decide)]; exact hs.entries
  · rw [hf .rowLen (by decide) (by decide)]; exact hs.length

theorem scan_idle (u : Mask m) {k : ℕ} (hk : u.card ≤ k) :
    scan u (k+1) = scan u k := by rw [scan_end u hk,scan_end _ (by omega)]

theorem rowScan_spec (ht : Stored a .row .rowLen G.row) (hb : G.Bounded D)
    (hi : l .msg = i) (hj : l .check = j)
    (hs : Stored a .adjacent .adjLen S) (ho : Ordered S i) :
    let b := rowScan.exec (shape m h p d D) l a
    Other .adjacent .adjLen a b ∧ Stored b .adjacent .adjLen (send S i (G.row j)) := by
  let s := shape m h p d D
  let R := fun t => send S i (scan (G.row j) t)
  let I := fun t b => Other .adjacent .adjLen a b ∧ Stored b .adjacent .adjLen (R t)
  have he : I (s.extent .D) (rowScan.exec s l a) := by
    unfold rowScan
    apply loop_spec I
    · simpa [R,I,scan_zero] using And.intro (Other.refl .adjacent .adjLen a) hs
    intro k b hkd hI
    let e := Function.update l .slot k
    have hr := keep_rows hI.1 ht
    have hh : j.val ≤ limit m h p d D := small _ (j.isLt.le.trans (le_max_right _ _))
    have hd : D ≤ limit m h p d D := by unfold limit; omega
    have hk : k ≤ limit m h p d D := (show k < D from hkd).le.trans hd
    have hlen : (load .rowLen 0 (.reg .check) - .reg .slot : Val).eval s b e =
        (G.row j).card - k := by
      simp only [s,e,eval,Function.update_self,Function.update_of_ne (show Var.check ≠ Var.slot
        by decide),hj,cap_eq,Nat.zero_min,min_eq_left hh,hr.length j,min_eq_left hk,
        min_eq_left ((hb j).trans hd)]
    change I (k+1) (exec s e b (.branch _ _ _))
    rw [exec,hlen]
    split
    · next hz =>
      have heq : R (k+1) = R k := by unfold R; rw [scan_idle _ (by omega)]
      rw [exec]
      exact ⟨hI.1,by rw [heq]; exact hI.2⟩
    · next hn =>
      have hu : k < (G.row j).card := by omega
      let z := (G.row j).orderEmbOfFin rfl ⟨k,hu⟩
      have hz : z.val ≤ limit m h p d D := small _ (z.isLt.le.trans (le_max_left _ _))
      have hev : (load .row (.reg .check) (.reg .slot) : Val).eval s b e = z := by
        simp only [s,e,eval,Function.update_self,Function.update_of_ne (show Var.check ≠ Var.slot
          by decide),hj,cap_eq,min_eq_left hh,min_eq_left hk]
        rw [hr.entries _ ⟨k,hu⟩]; exact min_eq_left hz
      have hnext : R (k+1) = receive (R k) i z := by
        simp only [R,scan_step _ hu,send_union,send_one,z]
      rw [exec,hev]
      have hpush := push_specification (p := p) (h := h) (d := d) (D := D)
        hI.2 (le_max_left _ _) (by decide) (j := z)
        (l := Function.update e .pivot z.val) (Function.update_self _ _ _)
        (i := i) (by simp [e,hi]) ((ho.send _) z)
      exact ⟨hI.1.trans hpush.1,by rw [hnext]; exact hpush.2⟩
  simpa only [s,size_eq,size,I,R,scan_end _ (hb j)] using he

theorem affected_symm (G : Graph m h) (i j : Fin m) : j ∈ G.affected i ↔ i ∈ G.affected j := by
  simp [Graph.affected,and_comm]

theorem near_spec (hc : Columns G a) (ht : Stored a .row .rowLen G.row)
    (hr : G.Regular d) (hb : G.Bounded D) (l : Env) :
    let b := near.exec (shape m h p d D) l a
    Other .adjacent .adjLen a b ∧ Stored b .adjacent .adjLen G.affected := by
  apply gather_spec (m := m) (n := m) (shape m h p d D) rfl .m rfl
    G.affected G.affected (affected_symm G) a l (columnScan rowScan)
  intro i b hf hs
  have hc' : Columns G b := by unfold Columns; rw [hf .col (by decide) (by decide)]; exact hc
  apply columnScan_spec (p := p) (D := D) hc' hr
    (l := Function.update l .msg i.val) (i := i) (Function.update_self _ _ _) hs
    (before_ordered _ i) (by decide) G.row rowScan
  intro j R c e hc'' hR ho hi hj
  exact rowScan_spec (keep_rows (hf.trans hc'') ht) hb hi hj hR ho

theorem populate_spec (hc : Columns G a) (hr : G.Regular d) (hb : G.Bounded D) (l : Env) :
    Tables G (populate.exec (shape m h p d D) l a) := by
  obtain ⟨hf,hs⟩ := rows_spec (p := p) (D := D) hc hr l
  let b := rows.exec (shape m h p d D) l a
  have he : Columns G b := by unfold Columns b; rw [hf .col (by decide) (by decide)]; exact hc
  obtain ⟨hn,ht⟩ := near_spec (p := p) he hs hr hb l
  have hr' := keep_rows hn hs
  rw [populate,exec]
  refine ⟨?_,hr'.entries,hr'.length,ht.entries,ht.length⟩
  rw [hn .col (by decide) (by decide)]
  exact he

end LinearQFT.DecodeRAM
