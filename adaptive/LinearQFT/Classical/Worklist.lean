import LinearQFT.Classical.Visit

/-!
The full binary decoder agrees with Graph.binary on every input, regardless
of sparsity. In particular this is a worst-branch implementation theorem.
-/

namespace LinearQFT.DecodeRAM
open Decoder Decoder.Graph RAM RAM.Expr RAM.Cmd

variable {m h p d D : ℕ} {a : Mem} {G : Graph m h}

theorem run_empty (G : Graph m h) (c : Cursor m h) (hc : c.stack = []) (n : ℕ) :
    G.run n c = c := by cases n <;> simp [run, hc]

theorem run_step (G : Graph m h) (c : Cursor m h) (n : ℕ) :
    G.run (n+1) c = step G (G.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    cases hc : c.stack with
    | nil => rw [run_empty G c hc,run_empty G c hc,step,hc]
    | cons i t => simpa only [run, hc] using ih (G.visit c i t)

theorem loop_agrees (ht : Tables G a) (hr : G.Regular d) (hb : G.Bounded D)
    {r : Mask h} (hu : HasMask (a .unsat 0) r) (l : Env) :
    let s := shape m h p d D
    let b := exec s l a (initStack ▷ .loop .pass .fuel pop)
    Preserves a b ∧ Matches s b (G.result d D r) := by
  let s := shape m h p d D
  let I := fun n b =>
    let c := G.run n (start m r)
    (Preserves a b ∧ Matches s b c) ∧ remaining d D c ≤ s.cap
  suffices hh : I (s.extent .fuel) (exec s l (initStack.exec s l a) (.loop .pass .fuel pop)) from
    hh.1
  apply loop_spec I
  · exact ⟨init_spec a l hu,(start_budget m d D r).trans
      (show budget m h d D ≤ limit m h p d D by unfold limit; omega)⟩
  intro n b _ hn
  obtain ⟨⟨hf,hs⟩,hc⟩ := hn
  have hp := pop_spec (hf.tables ht) hr hb hs hc (Function.update l .pass n)
  dsimp only [I]
  rw [run_step]
  exact ⟨⟨hf.trans hp.1,hp.2⟩,(step_budget hr hb _).trans hc⟩

theorem clear_spec (a : Mem) (l : Env) :
    let b := zeroGuess.exec (shape m h p d D) l a
    Preserves a b ∧ HasMask (b .guess 0) (∅ : Mask m) := by
  simp only [zeroGuess,tab_exec,eval,Nat.zero_min,size_eq,size]
  constructor
  · intro k hg _ _ _; simp [write,hg]
  intro i
  simp

theorem binary_spec (ht : Tables G a) (hr : G.Regular d) (hb : G.Bounded D)
    {r : Mask h} (hu : HasMask (a .unsat 0) r) (l : Env) :
    let b := binary.exec (shape m h p d D) l a
    Preserves a b ∧ HasMask (b .guess 0) (G.binary d D r) := by
  let s := shape m h p d D
  let b := exec s l a (initStack ▷ .loop .pass .fuel pop)
  obtain ⟨hf,hh⟩ := loop_agrees (p := p) ht hr hb hu l
  have he := residual_spec hh.unsat l (m := m) (p := p) (d := d) (D := D)
  change let t := exec s l b (branch (.total .check .h (.load .unsat 0 (.reg .check))) zeroGuess .idle)
         Preserves a t ∧ HasMask (t .guess 0) (G.binary d D r)
  change (total .check .h (.load .unsat 0 (.reg .check)) : Val).eval s b l = _ at he
  simp only [exec, he, Finset.card_eq_zero, Graph.binary]
  split
  · exact ⟨hf,hh.guess⟩
  · have hh' := clear_spec b l (m := m) (h := h) (p := p) (d := d) (D := D)
    exact ⟨hf.trans hh'.1,hh'.2⟩

end LinearQFT.DecodeRAM
