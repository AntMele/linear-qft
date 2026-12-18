import LinearQFT.Quantum.Statistics

/-!
The introductory statement about r substitutions. Intervening channels
may change the register layout. Each substituted call is permitted its
own reference system and its own approximation.
-/

namespace LinearQFT

inductive Replacements (ε : ℝ) :
    {A : Type} → [Fintype A] → ℕ → Sq A → Sq A → Prop
  | start {A : Type} [Fintype A] {X : Sq A} (h : TraceLE X 1) : Replacements ε 0 X X
  | same {A B : Type} [Fintype A] [Fintype B] {r : ℕ} {X Y : Sq A} {F : Process A B}
      (h : Replacements ε r X Y) (hf : F.TP) : Replacements ε r (F.act X) (F.act Y)
  | call {A B R : Type} [Fintype A] [Fintype B] [Fintype R] [DecidableEq R]
      {r : ℕ} {X Y : Sq (A × R)} {F G : Process A B} (h : Replacements ε r X Y)
      (hf : F.TP) (hg : G.TP) (hd : F.DiamondLE G ε) :
      Replacements ε (r+1) ((F.withRef R).act X) ((G.withRef R).act Y)

variable {A B : Type} [Fintype A] [Fintype B] {ε : ℝ} {r : ℕ} {X Y : Sq A}

theorem Replacements.error (h : Replacements ε r X Y) :
    TraceLE X 1 ∧ TraceLE (X-Y) (r*ε) := by
  induction h with
  | start h => exact ⟨h,by simpa using (TraceLE.zero (A := _))⟩
  | same h hf ih =>
    rw [← Process.act_sub]
    exact ⟨hf.contract ih.1,hf.contract ih.2⟩
  | @call A B R _ _ _ _ r X Y F G h hf hg he ih =>
    refine ⟨(hf.withRef R).contract ih.1,?_⟩
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    refine (he R X ih.1).triangle ?_
    rw [← Process.act_sub]
    exact (hg.withRef R).contract ih.2

theorem replacement_statistics (h : Replacements ε r X Y) (M : Process A B) (hm : M.TP) :
    TraceLE (X-Y) (r*ε) ∧ M.variation X Y ≤ r*ε/2 :=
  ⟨h.error.2,Process.variation_le hm h.error.2⟩

end LinearQFT
