import UnitaryQFT.Product.SecondAxisBudget
import UnitaryQFT.Product.BandAngle
import UnitaryQFT.Encoding.Scatter

/-! The two calls use the same phase circuit. In the first call, the
input for the check words is shifted by z. In the inner correction
there is no shift. -/
noncomputable section
namespace UnitaryQFT.Product.SecondAxis
open LinearQFT Finset Seed Residual
open scoped Classical ComplexConjugate Real
variable {k C D m : ℕ} {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
local notation "G" => Grid (2^m) (Fin k)
local notation "P" => Planes R m

variable (F : Seed.Family k C R) (H : Seed.Family k D S)

def outerAngles (w : ℕ) (z y : G) :=
  Band.angle w (Sum.elim y (-Encoding.applyWords F.check (y+z)))

def innerAngles (wi : ℕ) (r : P) :=
  outerAngles H wi 0 (Mask.translate F r)

def secondFactor (wi : ℕ) (Li : ℝ) (z : G) (r : P) :=
  Residual.inner (Mask.translate H) H (innerAngles F H wi r) Li z

def bandModel (w wi : ℕ) (L Li : ℝ) :=
  model (m:=m) F (outerAngles F w) (secondFactor F H wi Li) L

omit [DecidableEq R] in
theorem compatible (w : ℕ) : Compatible (m:=m) (outerAngles F w) (Band.angle w) where
  left z y := by funext j i; rfl
  right z y := by
    funext j i
    simp only [Mask.right,outerAngles, Band.angle,Sum.elim_inr,zero_add,add_sub_cancel]
  symm := Band.symm w

end UnitaryQFT.Product.SecondAxis
