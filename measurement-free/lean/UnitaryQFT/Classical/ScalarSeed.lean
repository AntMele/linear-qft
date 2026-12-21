import UnitaryQFT.Classical.Seed
import UnitaryQFT.Classical.SeedConfigs
import UnitaryQFT.Classical.Scalar

/-! Interpret the four integer coordinates of a path sum in the
quadratic tower used by the executable norm test. The first layer
contains the eighth root of unity, so no additional roots are needed. -/
namespace UnitaryQFT.Preprocessing
variable {n m : ℕ}

namespace Exact.Coeff

def eighth (hm : 1 ≤ m) : Scalar m :=
  let c := Rad.rat (1/2) * Rad.tower 1 hm
  ⟨c,c⟩

@[simp] theorem eighth_val (hm : 1 ≤ m) : (eighth hm).val = ζ := by
  rw [ζ, show (Real.pi:ℂ) * Complex.I / 4 = ((Real.pi / 4 : ℝ):ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    Real.sin_pi_div_four, Real.cos_pi_div_four]
  apply Complex.ext <;>
    simp [eighth, Scalar.val, Rad.val_tower, Rad.val_rat, Rad.root] <;> ring

def asScalar (z : Coeff) (d : ℕ) (hm : 1 ≤ m) : Scalar m :=
  let w := eighth hm
  let a := Scalar.add (Scalar.rat z.a) (Scalar.mul (Scalar.rat z.b) w)
  let b := Scalar.add a (Scalar.mul (Scalar.rat z.c) (w.power 2))
  let c := Scalar.add b (Scalar.mul (Scalar.rat z.d) (w.power 3))
  Scalar.mul c (Scalar.rat (1/2^d))

@[simp] theorem asScalar_val (z : Coeff) (d : ℕ) (hm : 1 ≤ m) :
    (z.asScalar d hm).val = z.val d := by
  simp [asScalar, val, div_eq_mul_inv]

end Exact.Coeff

def exactRun (hm : 1 ≤ m) (gs : List (Gate n)) (x y : Fin n → Bool) : Scalar m :=
  (Seed.eval gs x y).asScalar gs.length hm

@[simp] theorem exactRun_val (hm : 1 ≤ m) (gs : List (Gate n)) (x y : Fin n → Bool) :
    (exactRun hm gs x y).val = run gs x y := by
  rw [exactRun,Exact.Coeff.asScalar_val,Seed.correct]

end UnitaryQFT.Preprocessing
