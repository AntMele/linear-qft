import HexagonV2.Arrange.Forward

/-!
# Reversing all overlapping additions in parallel
-/

noncomputable section
namespace HexagonV2.Arrange
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


theorem carry_cost :
    ∃ c, ∀ q g : ℕ, Computes (carries (q:=q) (g:=g))
      (c*((g+1)*(q+1))) (c*(q+1+Nat.clog 2 (g+1))) := by
  obtain ⟨a,ha⟩ := next_cost
  obtain ⟨b,hb⟩ := Scan.cost Bool
  obtain ⟨c,hc⟩ := Local.of_fun (fun f : Step Bool => f false)
  refine ⟨a+2*b+c+60+10*width (Step Bool),?_⟩
  intro q g
  have p := ((selected_cost q g).seq ((ha q).rows (Fin g))).seq
    (pad_cost (Step Bool) g (g+1))
  have h := (p.seq (hb (g+1))).seq (hc.rows (Fin (g+1)))
  exact h.mono (by simp only [Fintype.card_fin]; ring_nf; omega) (by ring_nf; omega)

theorem original_cost :
    ∃ c, ∀ q g : ℕ, Computes (original (q:=q) (g:=g))
      (c*((g+1)*(q+1))) (c*(q+1+Nat.clog 2 (g+1))) := by
  obtain ⟨a,ha⟩ := carry_cost
  obtain ⟨b,hb⟩ := bias_cost
  refine ⟨a+b+10,?_⟩
  intro q g
  have p := ((Pick.fst (Row q (g+1)) (Row q g)).compute.fork (ha q g)).output
    (split_layout _ _ _).symm
  have h := p.seq ((hb q true).rows (Fin (g+1)))
  exact h.mono (by simp only [Row,width_array,width_word,Fintype.card_fin]; ring_nf; omega)
    (by ring_nf; omega)

theorem restore_cost :
    ∃ c, ∀ q g : ℕ, Computes (restore (q:=q) (g:=g))
      (c*((g+1)*(q+1))) (c*(q+1+Nat.clog 2 (g+1))) := by
  obtain ⟨a,ha⟩ := original_cost
  obtain ⟨b,hb⟩ := Scan.adder
  refine ⟨2*a+b+30,?_⟩
  intro q g
  have p := (ha q g).seq (take_cost (Word q) (Fin.castSucc_injective g))
  have f := ((Pick.snd (Row q (g+1)) (Row q g)).compute.fork p).output
    (split_layout _ _ _).symm
  have h := (ha q g).fork (f.seq ((hb true q).rows (Fin g)))
  have he := Nat.mul_le_mul_left b (Nat.add_le_add_right (round_length q).2 1)
  exact h.mono (by simp only [Row,width_array,width_word,Fintype.card_fin]; ring_nf; omega)
    (by ring_nf at he ⊢; omega)

theorem advance_move :
    ∃ c, ∀ q g : ℕ, Moves (advance (q:=q) (g:=g))
      (c*((g+1)*(q+1))) (c*(q+1+Nat.clog 2 (g+1))) := by
  obtain ⟨a,ha⟩ := advance_cost
  obtain ⟨b,hb⟩ := restore_cost
  refine ⟨18*(a+b)+56,?_⟩
  intro q g
  exact ((ha q g).asMove (hb q g) undo).mono
    (by simp only [Two,Row,width_prod,width_array,width_word,Fintype.card_fin]; ring_nf; omega)
    (by ring_nf; omega)

end HexagonV2.Arrange
