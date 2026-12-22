import HexagonV2.PassCost.Raw

/-!
# The normalized product phase on K words

This includes the two coherent checks of Appendix A.2. The tests, the
comparison with the acceptance threshold and the two reflections act
on the same work registers as in the error analysis.
-/

noncomputable section
namespace HexagonV2.PassCost
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Checks HexagonV2.Twice HexagonV2.Erase UnitaryQFT UnitaryQFT.Preprocessing

open HexagonV2.CheckCost HexagonV2.Boost
variable {A R W X : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype R] [DecidableEq R] [Reg R] [Fintype W] [DecidableEq W] [Reg W]
  [Fintype X] [DecidableEq X] [Reg X] {n l u v w : ℕ}

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {s t a b d g k q r C D M P : ℕ} {E : Matrix J I ℤ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


variable {T : Test (ListWord I s) W} {U : Sq (Word s × R)}

def phaseWidth (C D l : ℕ) := enlarged (enlarged C D) D + l
def phaseRate (H : Control) (C D l g u : ℕ) :=
  boostRate H (phaseWidth C D l) (outer H C D g u)

omit [Fintype R] [DecidableEq R] in
theorem space_copies (I : Type) [Fintype I] [DecidableEq I] (hw : width R ≤ C*q) :
    width (I → R) ≤ C*(Fintype.card I*q) := by
  rw [width_array,mul_left_comm C]
  exact Nat.mul_le_mul_left _ hw

omit [Fintype R] [DecidableEq R] [Fintype W] [DecidableEq W] in
theorem phase_space (hn : Limits (Fintype.card I*q) q) (hs : s ≤ 2*q)
    (hw : width R ≤ C*q) (hh : width W ≤ D*(Fintype.card I*q))
    (hr : 2*r+7 ≤ l*(Fintype.card I*q)) :
    width (PhaseWork I s R W r) ≤ phaseWidth C D l*(Fintype.card I*q) := by
  unfold PhaseWork
  rw [width_prod,width_word,phaseWidth,add_mul]
  exact Nat.add_le_add (space_bound hn hs (space_bound hn hs (space_copies I hw) hh) hh) hr

omit [Fintype R] [DecidableEq R] [Fintype W] [DecidableEq W] in
theorem phase_zero (h₀ : T.start = zeros W) (r : ℕ) :
    phaseStart T (zeros R) r = zeros (PhaseWork I s R W r) := by
  simp only [phaseStart,cleanStart,ready,PhaseWork,Outer,Space,zeros_prod,words_zero,
    h₀,zeros_bool,zeros_array,zeros_word]

theorem phase_cost (H : Control) (hn : Limits (Fintype.card I*q) q) (hs : s ≤ 2*q)
    (hw : width R ≤ C*q) (hh : width W ≤ D*(Fintype.card I*q))
    (h₀ : T.start = zeros W)
    (ht : Chosen T.unitary (g*(Fintype.card I*q)) (g*q))
    (hu : Builds U (u*q) (u*q)) (hr : 2*r+7 ≤ l*(Fintype.card I*q)) :
    Builds (Twice.phase T (zeros R) U r) (phaseRate H C D l g u*(Fintype.card I*q))
      (phaseRate H C D l g u*q) := by
  have ha := space_bound hn hs (space_bound hn hs (space_copies I hw) hh) hh
  have hb := raw H hn hs (space_copies I hw) hh h₀ ht (copies I hu)
  have he : cleanStart T (fun _ : I => zeros R) =
      zeros (Outer (ListWord I s) (I → R) W) := by
    simp only [cleanStart,ready,Outer,Space,zeros_prod,words_zero,h₀,zeros_bool,zeros_array]
  rw [Twice.phase,phaseUnit,batchInit,batchRaw,he,← zeros_array]
  apply Boost.normalize (c:=phaseWidth C D l) H hn hb
  · rw [phaseWidth,add_mul]; exact ha.trans (Nat.le_add_right _ _)
  · rw [phaseWidth,add_mul]; exact hr.trans (Nat.le_add_left _ _)

end HexagonV2.PassCost
