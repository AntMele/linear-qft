import UnitaryQFT.Shifts.SeedDecoder

/-! Possible leaf sets of the binary witnesses in Appendix F.
We retain the sets with the full number of leaves when we take
the union bound. Distinct trees can give the same set. -/

noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT Subword Finset

variable {I : Type} [DecidableEq I]

def witnesses (moves : ℕ → I → Finset I) : ℕ → I → Finset (Finset I)
  | 0, i => {{i}}
  | u+1, i => (moves (u+1) i).biUnion fun l => (moves (u+1) i).biUnion fun r =>
    (witnesses moves u l).biUnion fun A => (witnesses moves u r).image fun B => A ∪ B

end UnitaryQFT.Voting
