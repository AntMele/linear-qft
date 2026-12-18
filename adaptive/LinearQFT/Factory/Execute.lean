import LinearQFT.Factory.Size

/-! Running the factory with the chosen precision and number of consumers. -/

noncomputable section
namespace LinearQFT
open Resource Factory Slot

namespace Factory.Setup
variable {p : ℕ} {ε : ℝ} {A : Type} [Fintype A] [DecidableEq A]

/-- At small widths prepare the individual states exactly. Otherwise use
the correction and recycling circuit with the chosen batch size. -/
def execute (S : Setup) (ε : ℝ) (l : List (Slot p A)) : Process A A :=
  if p < S.band then ideal l
  else run (S.code p l.length ε) S.band (S.count p l.length ε) l

theorem execute_tp (S : Setup) (ε : ℝ) (l : List (Slot p A)) : (S.execute ε l).TP := by
  unfold execute
  split
  · exact ideal_tp _
  · exact run_tp _ _ _ _

theorem execute_error (S : Setup) (hp : 0 < p) (hε : 0 < ε) (l : List (Slot p A)) :
    (S.execute ε l).DiamondLE (ideal l) ε := by
  unfold execute
  split
  · exact (Process.DiamondLE.refl _).mono hε.le
  · exact (interleaved_error (S.code p l.length ε) S.narrow _ l
      (S.enough p l.length ε)).mono (S.budget l.length hp hε)

end Factory.Setup

end LinearQFT
