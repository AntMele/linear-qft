import HexagonV2.Frame.Family

/-!
# Padding a shorter input without increasing the order of the depth

Changing a circuit's input and output layouts by different permutations
requires a physical wire permutation. We include its cost.
-/

noncomputable section
namespace HexagonV2.Frame
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t : ℕ} {η ε : ℝ}
open HexagonV2.Arrange HexagonV2.Simulation HexagonV2.Correction HexagonV2.Twice


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


open LinearQFT.Blocks

theorem new_layout {U : Sq A} (h : Approx U c d η) {e f : B ≃ A}
    (he : Wiring e) (hf : Wiring f) :
    Approx (U.submatrix e f) (c+352*width B) (d+189) η := by
  let w := f.trans e.symm
  have hw : Wiring w := hf.trans he.symm
  have hh := (h.change hf).after (wire_move hw).builds (perm_iso w)
  convert hh using 1
  ext i j
  change _ = (perm w * U.submatrix f f) i j
  rw [perm_mul]
  simp [w]

theorem pad {P : ℕ} (h : Approx (qft P) c d η) (hs : s ≤ P) :
    Approx (qft s) (c+416*P) (d+252) η := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hs
  have hh := new_layout h (Wiring.out s t) (Wiring.join s t)
  have he := hh.after ((word_hadamards t).adjoint.right (Word s))
    ((adj_iso (Shifts.wordHadamards_gates t).iso).onRight _)
  have pk := remove_padding (s:=s) (Shifts.wordHadamards_gates t).iso
    (Shifts.wordHadamards_apply t)
  apply (he.hide (qft_iso _) ?_).mono
  · simp only [width_word,width_prod]; omega
  · omega
  · exact le_rfl
  · rw [zeros_word]; exact pk

theorem round_up (m : ℕ) (hm : 1 ≤ m) :
    m ≤ 2^Nat.clog 2 m ∧ 2^Nat.clog 2 m ≤ 2*m := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  by_cases h : 1 < m
  · have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    have hg := Nat.clog_pos (by decide : 1 < 2) h
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos hg,pow_succ]
    omega
  · rw [show m=1 by omega,Nat.clog_one_right]; decide

end HexagonV2.Frame
