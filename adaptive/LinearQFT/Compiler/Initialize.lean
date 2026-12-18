import LinearQFT.Compiler.Product

/-! Initialize every slot of the bank with two independent copies. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

namespace Phases
variable {I : Type} [Fintype I] [DecidableEq I] {w : ℕ}

theorem cell_cost (hw : 3 ≤ w) {c : ℂ} (hc : ‖c‖ = 1) :
    Prepared (cell c true) (2*singlePrice w) (36/(2:ℝ)^w) := by
  have h : Prepared (cat c) (singlePrice w) (18/(2:ℝ)^w) :=
    ⟨cat_len _ hc,fun A _ _ _ => prepare_cat A hw hc⟩
  rw [two_mul,show 36/(2:ℝ)^w = 18/2^w + 18/2^w by ring]
  exact h.pair h

theorem prepare (hw : 3 ≤ w) (C : Phases I) :
    Prepared (C.pack.state (full I)) (Fintype.card I*(2*singlePrice w))
      ((Fintype.card I:ℝ)*(36/(2:ℝ)^w)) := by
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl he =>
      have hz : Fintype.card I = 0 := Fintype.card_eq_zero
      rw [← hn,hz,Nat.cast_zero,zero_mul,zero_mul]
      refine ⟨C.pack.unit _,?_⟩
      intro A _ _ _
      have hv : C.pack.state (full I) = basis (zeros (I → Cell)) := by
        apply funext
        intro (x : I → Cell)
        change (∏ i : I, cell (C.z i) true (x i)) = basis (zeros (I → Cell)) x
        simp [Subsingleton.elim x (zeros (I → Cell))]
      rw [hv]
      have h := Runtime.reset A (I → Cell)
      rw [width_array,hz,zero_mul] at h
      exact Compiled.exact h
    | inr ne =>
      let i := Classical.choice ne
      have hd := cut_card i
      have ht := ih (Fintype.card (ExceptAt i)) (by omega) (C.omitAt i) rfl
      have hp := (cell_cost hw (C.unit i)).pair ht
      rw [← hn,hd,add_mul,one_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact hp.view (cut_wire i Cell) (fun x => C.split (full I) i x)

theorem width_pack (C : Phases I) : width C.pack.W = Fintype.card I*2 := by
  change width (I → Bool × Bool) = _
  simp

end Phases

end LinearQFT.Compiler
