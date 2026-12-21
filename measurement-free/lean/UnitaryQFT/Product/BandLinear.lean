import UnitaryQFT.Product.FixedUpper
import UnitaryQFT.Product.BandMask

/-! The masking estimate leaves only the Taylor sampler to construct.
DigitLinear proves this last estimate and combines the two. -/
namespace UnitaryQFT.Product.Cyclic.Fixed

theorem local_of_selection (h : LinearSelection) : LocalPhases := by
  obtain ⟨k,hk,hb⟩ := Net.available_scale.exists
  exact ⟨h,k,hk,hb,transcript k⟩

theorem bounds_of_selection (h : LinearSelection) : CircuitBounds :=
  bounds_of_local (local_of_selection h)

end UnitaryQFT.Product.Cyclic.Fixed
