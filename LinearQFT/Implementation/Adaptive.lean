import LinearQFT.Factory.Execute
import LinearQFT.Implementation.Schedule

/-!
The channel in Section V, before the separate Clifford+T compilation.
It uses one batch at a time. No promise about a source of ideal Choi
states or a decoding success event appears in the accuracy theorem.
-/

noncomputable section
namespace LinearQFT
open Resource Factory Slot Blocks

namespace Blocks.Layout
variable {n b L : ℕ} {ε : ℝ}

def adaptive (s : Layout b n L) (S : Setup) (ε : ℝ) : Process (Word n) (Word n) :=
  s.finish (S.execute (ε/4) s.schedule)

theorem adaptive_tp (s : Layout b n L) (S : Setup) (ε : ℝ) :
    (s.adaptive S ε).TP := s.finish_tp (S.execute_tp _ _)

theorem adaptive_error (s : Layout (width n (ε/8)) n L) (S : Setup) (hε : 0 < ε) :
    (s.adaptive S ε).DiamondLE (fourierChannel n) (ε/2) := by
  have hb := s.dimensions.2.2.1
  have hf := S.execute_tp (ε/4) s.schedule
  have he := S.execute_error (by omega) (by positivity : 0 < ε/4) s.schedule
  exact (s.finish_error hf he (s.target (by positivity)) (by positivity)).mono (by linarith)

end Blocks.Layout

/-- All widths, including a possible short last block. -/
def chosenLayout (n : ℕ) (ε : ℝ) (hn : 0 < n) (hε : 0 < ε) (h1 : ε ≤ 1) :
    Σ L, Layout (width n (ε/8)) n L :=
  let H := layout_exists (width_pos hn (by positivity : 0 < ε/8) (by linarith)) hn
  ⟨H.choose, Classical.choice H.choose_spec⟩

def algorithm (S : Setup) (n : ℕ) (ε : ℝ) (hn : 0 < n) (hε : 0 < ε) (h1 : ε ≤ 1) :
    Process (Word n) (Word n) :=
  (chosenLayout n ε hn hε h1).2.adaptive S ε

/-- The factor 1/2 reserves half of the accuracy budget for compilation. -/
theorem finite_accuracy (S : Setup) {n : ℕ} {ε : ℝ} (hn : 0 < n) (hε : 0 < ε)
    (h1 : ε ≤ 1) :
    (algorithm S n ε hn hε h1).TP ∧
    (algorithm S n ε hn hε h1).DiamondLE (fourierChannel n) (ε/2) := by
  let s := (chosenLayout n ε hn hε h1).2
  exact ⟨s.adaptive_tp S ε, s.adaptive_error S hε⟩

end LinearQFT
