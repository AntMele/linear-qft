import UnitaryQFT.Decoder.GridState

/-! Compact storage during reconstruction in Appendix F. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def restored (P : Partitions I) (t u : ℕ) (E : Finset I) : Banks P (u+1) :=
  record P (u+1) (P.store (u+1) E (P.assign u (t-u) E))

end UnitaryQFT.Voting.Grid
