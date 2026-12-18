import LinearQFT.Hardware.Return
import LinearQFT.Control.Complete

/-! Every sequence of answers determines a unique trace. All addresses are valid and all output wires coincide with the data wires. -/

noncomputable section
namespace LinearQFT.Hardware
open Circuit Assembly Compiler Matrix

open Control

def Addressed {n : ℕ} (H : Process (Word n) (Word n)) (g a : ℕ) :=
  ∃ (S : Set Wire) (t : H.Outcome → Tape),
    S.Finite ∧ S.ncard ≤ a ∧ Good S (word data n) ∧
    Exec S S (word data n) (word data n) H t ∧
    Causal (traceOf t) ∧ (∀ w, ∃! i, Follows w (t i)) ∧
    ∀ i, Fits (S ∪ Set.range (word data n)) (t i) ∧ Cost (t i) g

theorem causal {I : Type} {t : I → Tape} (h : Dialogue t) : Causal (traceOf t) := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact (h.separated i j).imp_left (congrArg t)

theorem reserve (n k : ℕ) :
    ∃ S : Set Wire, S.Finite ∧ S.ncard = k ∧ Good S (word data n) := by
  refine ⟨Set.range (word transfer k),Set.finite_range _,?_,word_injective _ _,?_⟩
  · rw [Set.ncard_range_of_injective (word_injective _ _),Nat.card_eq_fintype_card]
    exact width_word _
  · rintro i ⟨j,h⟩
    exact (by decide : Register.transfer ≠ Register.data) (congrArg Wire.reg h)

theorem addressed {n g : ℕ} {F : Process (Word n) (Word n)} (h : Runtime F (fun _ => g)) :
    ∃ H, H.TP ∧ H.DiamondLE F 0 ∧ Addressed H (g+10*n) (g+2*n) := by
  obtain ⟨S,hs,hk,hx⟩ := reserve n (g+2*n)
  obtain ⟨t,ht,hu⟩ := restore h hs hx (by rw [width_word,hk])
  have hd := physical_dialogue ht
  refine ⟨_,ht.tp,equal F,S,t,hs,hk.le,hx,ht,causal hd,hd.exactly,fun i =>
    ⟨(ht.safe hx).2.2 i,?_⟩⟩
  simpa only [width_word] using hu i

end LinearQFT.Hardware
