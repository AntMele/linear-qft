import LinearQFT.Classical.Stack

/-! A single RAM iteration agrees with the mathematical worklist step. -/

namespace LinearQFT.DecodeRAM
open Decoder Decoder.Graph Finset RAM RAM.Expr RAM.Cmd
open scoped symmDiff

variable {m h p d D : ℕ} {a : Mem} {G : Graph m h} {c : Cursor m h}
  {i : Fin m} {t : List (Fin m)}

theorem flip_spec (ht : Tables G a) (hr : G.Regular d) (hb : G.Bounded D)
    (hc : Matches (shape m h p d D) a c) (hs : c.stack = i :: t)
    (hf : remaining d D c ≤ limit m h p d D)
    (l : Env) (hi : l .head = i) (hl : l .tail = t.length)
    (he : G.eligible c.unsat i) :
    let b := flipBit.exec (shape m h p d D) l a
    Preserves a b ∧ Matches (shape m h p d D) b (G.visit c i t) := by
  let s := shape m h p d D
  let a' := (toggle .guess (.reg .head)).exec s l a
  let a'' := changeChecks.exec s l a'
  have hg : (reg .head : Val).eval s a l = i := by
    rw [eval,hi]
    exact min_eq_left (small _ (i.isLt.le.trans (le_max_left _ _)))
  obtain ⟨hu,hg'⟩ := toggle_spec hc.guess hg
  have hp : Preserves a a' := fun k h _ _ _ => hu k h
  have hu' : HasMask (a' .unsat 0) c.unsat := by
    rw [show a' .unsat = a .unsat from hu _ (by decide)]
    exact hc.unsat
  obtain ⟨hv, hv'⟩ := changes_spec (hp.tables ht) hr hu' l hi
  have hp' : Preserves a' a'' := fun k _ h _ _ => hv k h
  have hs' : HasList (a'' .stack 0) t (limit m h p d D - t.length) := by
    have hh := hc.stack
    have hx := hc.fits
    rw [hs] at hh hx
    have hvv : a'' .stack = a' .stack := hv _ (by decide)
    have huu : a' .stack = a .stack := hu _ (by decide)
    rw [hvv,huu]
    exact (split_stack hh hx).2
  have hout : (G.affected i).card + t.length ≤ limit m h p d D := by
    have hh := (visit_budget hr hb hs).1.le.trans hf
    simp only [remaining, visit, if_pos he, List.length_append, length_sort] at hh
    exact (Nat.le_add_right _ _).trans hh
  obtain ⟨hw,hd,hstack⟩ := push_spec (hp'.tables (hp.tables ht)) hr hb hs' hout l hi hl
  have hg'' : a'' .guess = a' .guess := hv _ (by decide)
  rw [visit, if_pos he]
  refine ⟨fun k x y z u => (hw k u z).trans ((hp.trans hp') _ x y z u),
    ?_,?_,hd,?_,hstack⟩
  · rw [show flipBit.exec (shape m h p d D) l a Bank.guess = a' Bank.guess from
          (hw _ (by decide) (by decide)).trans hg'']
    exact hg'
  · rw [show flipBit.exec (shape m h p d D) l a Bank.unsat = a'' Bank.unsat from
          hw .unsat (by decide) (by decide)]
    exact hv'
  · simpa using hout

theorem skip_spec (hc : Matches (shape m h p d D) a c) (hs : c.stack = i :: t)
    (l : Env) (hl : l .tail = t.length) (he : ¬ G.eligible c.unsat i) :
    let b := (put .depth 0 0 (.reg .tail) : Code).exec (shape m h p d D) l a
    Preserves a b ∧ Matches (shape m h p d D) b (G.visit c i t) := by
  have hh := hc.stack
  have hx := hc.fits
  rw [hs] at hh hx
  have hf : t.length ≤ limit m h p d D := (Nat.le_succ _).trans hx
  simp only [exec, eval, hl, cap_eq, Nat.zero_min, min_eq_left hf, visit, if_neg he]
  refine ⟨?_,?_,?_,?_,hf,?_⟩
  · intro k _ _ _ hn; simp [write,hn]
  · simpa [write] using hc.guess
  · simpa [write] using hc.unsat
  · simp [write]
  · simpa [write] using (split_stack hh hx).2



def step (G : Graph m h) (c : Cursor m h) :=
  match c.stack with
  | [] => c
  | i :: rest => G.visit c i rest

theorem step_budget (hr : G.Regular d) (hb : G.Bounded D) (c : Cursor m h) :
    remaining d D (step G c) ≤ remaining d D c := by
  unfold step
  cases hs : c.stack with
  | nil => exact le_rfl
  | cons i t => exact (visit_budget hr hb hs).1.le

theorem pop_spec (ht : Tables G a) (hr : G.Regular d) (hb : G.Bounded D)
    (hc : Matches (shape m h p d D) a c)
    (hf : remaining d D c ≤ limit m h p d D) (l : Env) :
    let b := pop.exec (shape m h p d D) l a
    Preserves a b ∧ Matches (shape m h p d D) b (step G c) := by
  let s := shape m h p d D
  have hd : (load .depth 0 0 : Val).eval s a l = c.stack.length := by
    simp only [eval,Nat.zero_min,hc.depth]
    exact min_eq_left hc.fits
  change Preserves a (pop.exec s l a) ∧ Matches s (pop.exec s l a) (step G c)
  cases hs : c.stack with
  | nil =>
    rw [hs,List.length_nil] at hd
    simp only [pop,exec,hd,if_pos,step,hs]
    exact ⟨Preserves.refl _,hc⟩
  | cons i t =>
    have hh := hc.stack
    have hx := hc.fits
    rw [hs] at hh hx hd
    have htop : (load .stack 0 (.limit - .load .depth 0 0) : Val).eval s a l = i := by
      have hz : (0 : Val).eval s a l = 0 := by simp only [eval,Nat.zero_min]
      rw [eval,eval_sub,hd,hz]
      change min (a .stack 0 (s.cap - _)) s.cap = _
      rw [(split_stack hh hx).1]
      exact min_eq_left (small _ (i.isLt.le.trans (le_max_left _ _)))
    rw [List.length_cons] at hd
    let l' := Function.update l .head i.val
    let l'' := Function.update l' .tail t.length
    have htail : ((load .depth 0 0 - 1) : Val).eval s a l' = t.length := by
      have hw : 1 ≤ s.cap := by unfold s; rw [cap_eq]; unfold limit; omega
      have hd' : (load .depth 0 0 : Val).eval s a l' = t.length + 1 := hd
      rw [eval_sub,hd']
      change t.length + 1 - min 1 s.cap = _
      rw [min_eq_left hw,Nat.add_sub_cancel]
    have hi : l'' .head = i := by simp [l'',l']
    have hl : l'' .tail = t.length := by simp [l'']
    have heq : pop.exec s l a =
        if G.votes c.unsat i - d/2 = 0 then
          exec s l'' a (put .depth 0 0 (.reg .tail)) else flipBit.exec s l'' a := by
      rw [pop,exec.eq_5,hd,if_neg (by omega),exec.eq_6,htop]
      change exec s l' a _ = _
      rw [exec.eq_6,htail]
      change exec s l'' a _ = _
      rw [exec.eq_5,eval_sub,votes_spec l'' ht hr hc.unsat hi]
      rfl
    rw [heq,step,hs]
    split
    · exact skip_spec hc hs l'' hl (by unfold eligible; rw [hr i]; omega)
    · exact flip_spec ht hr hb hc hs hf l'' hi hl (by unfold eligible; rw [hr i]; omega)

end LinearQFT.DecodeRAM
