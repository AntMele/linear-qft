import UnitaryQFT.SeedMaker.Trace
import UnitaryQFT.SeedMaker.Width
import UnitaryQFT.Bootstrap.Trial

/-! We allow one unit of rounding error when testing the mean. The trace bound converts the two units allowed by the test into a uniform error bound. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace SeedMaker

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny Inner
open Filter
variable {w h n t m s d a b K C : ℕ} {z : Setup}

open Bootstrap Search
variable {f : Family}

open Calibration Exact
variable {A : Data s}


def guardBits (s : ℕ) := s+2+accuracy s

def passesSeed (s : ℕ) (gs : List (Gate n)) :=
  enough (evaluate (collect (Seed.raw s gs)) (guardBits s))
    (Calibration.shift s (guardBits s) (gs.length+2*s)) (accuracy s)

theorem criteria (gs : List (Gate n)) (hs : 3 ≤ s) :
    ((∀ x y, ‖Seed.diagonal s gs x y - χ (x*y)‖ ≤ 1/(2:ℝ)^accuracy s) →
      passesSeed s gs = true) ∧
    (passesSeed s gs = true → ∀ x y, ‖Seed.diagonal s gs x y - χ (x*y)‖ ≤ 1/(2:ℝ)^s) := by
  have hd : Stable (Seed.raw s gs) gs.length := fun _ _ => Seed.disk _ _ _
  have hv := (Complex.abs_re_le_norm _).trans
    ((Calibration.estimate (collect (Seed.raw s gs)) (by omega : 2 ≤ s)
      (gs.length+2*s) (guardBits s)).trans
      ((mul_le_mul_of_nonneg_right (mean_mass hd) (by positivity)).trans_eq
        (by rw [guardBits,pow_add,pow_add]; field_simp; ring : _ = 1/(2:ℝ)^accuracy s)))
  rw [Complex.sub_re,abs_le] at hv
  rw [passesSeed,enough_iff,←Seed.raw_correct,
    show 2/(2:ℝ)^accuracy s = 2*(1/2^accuracy s) by ring]
  constructor
  · intro h
    have hh := (Complex.re_le_norm _).trans (mean_bound hs h)
    rw [Complex.sub_re,Complex.one_re] at hh
    linarith only [hv.1,hh]
  · intro h
    apply precise hs hd
    rw [show 3/(2:ℝ)^accuracy s = 3*(1/2^accuracy s) by ring]
    linarith only [hv.2,h]

end SeedMaker

end UnitaryQFT.Preprocessing.Wired
