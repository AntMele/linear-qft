import UnitaryQFT.Decoder.Geometry
import UnitaryQFT.Decoder.VoteMerge

/-! The finite coordinates used to realize the partitions of Appendix F. -/
noncomputable section
namespace UnitaryQFT.Voting
open Decoder

abbrev Position (t : ℕ) := Fin (t*(t+1)) → M4 ColorField
abbrev Polynomial4 := Polynomial (M4 ColorField)
abbrev AddressBits (u : ℕ) := Fin (8*u) → ZMod 2

end UnitaryQFT.Voting
