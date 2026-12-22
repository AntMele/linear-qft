import UnitaryQFT.Wide.Setup

/-! The circuits for the individual piece positions have the same size and error budgets. Multiplying the constant number of layers gives the full product phase. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Wide

open BitPlans Inner Calibration
variable {w a h m n i j r k p g C D s t b : ℕ}

open Filter Outer
variable {u : Correction.Settings}

def batchPins (m w : ℕ) := Arguments.pairOrder (Index.fin m) w

def layer (f : Ready u p) (i j : ℕ) :
    Net (portion (m:=count p) (w:=width p) (chunk u.outer.C p) i j)
      (Correction.tol (common u) p) (unitCost u*2^p) := by
  let h := chunk u.outer.C p
  let a := side u.outer.C p
  have ht := f.width_ok.pack
  by_cases hv : places (width p) h i j ≤ a
  · let r := Net.pull (direct f) (batchPins (count p) a)
      (majorPins (count p) (width p) a h i j) (major_read _ _ _ _ _ _)
    refine Net.bound (Net.same r (major_eq hv)) ?_ ?_
    · exact Correction.mono u.positive (Nat.le_add_right _ _) _
    · simp only [unitCost,add_mul,Index.fin,a]
      omega
  · have hl := lt_of_not_ge hv
    let r := Net.pull (correction f i j hl) (Routing.gridPins (count p) h h)
      (minorPins (count p) (width p) h i j) (minor_read _ _ _ _ _)
    change side u.outer.C p < _ at hl
    rw [f.width_ok.halves] at hl ht
    refine Net.bound (Net.same r (minor_eq hl)) ?_ ?_
    · exact Correction.mono (by decide : 0 < 4) (Nat.le_add_left _ _) _
    · simp only [unitCost,add_mul,h]
      omega

def cost (u : Correction.Settings) := blocks u.outer.C * (blocks u.outer.C * unitCost u)
def divisor (u : Correction.Settings) := 2*common u

theorem positive (u : Correction.Settings) : 0 < divisor u := by unfold divisor common;omega

def row (f : Ready u p) (i : ℕ) :
    Net (fun x : Input p => ∏ j : Fin (blocks u.outer.C), portion (chunk u.outer.C p) i j.val x)
      (blocks u.outer.C * Correction.tol (common u) p) (blocks u.outer.C * (unitCost u*2^p)) :=
  Net.product (batchPins (count p) (width p))
    (v:=fun j : Fin (blocks u.outer.C) => portion (chunk u.outer.C p) i j.val)
    (fun j => portion_unit _ _ j.val) (fun j => layer f i j.val)

def generate (f : Ready u p) :
    Net (Batch.ideal (I:=Fin (count p)) (s:=width p))
      (Correction.tol (divisor u) p) (cost u*2^p) := by
  let n := blocks u.outer.C
  let h := chunk u.outer.C p
  let v := fun i : Fin n => fun z : Input p => ∏ j : Fin n, portion h i.val j.val z
  have hv : ∀ i x, ‖v i x‖ = 1 := by
    intro i x
    simp [v,norm_prod,portion_unit]
  let r := Net.product (batchPins (count p) (width p)) hv (fun i => row f i.val)
  refine Net.bound (Net.same r (fun z => decompose z f.width_ok.bound)) f.error ?_
  unfold cost
  simp only [n,mul_assoc,le_refl]

theorem verified (f : Ready u p) :
    Size (generate f).circuit (cost u*2^p) ∧
    Approx (generate f).circuit Batch.ideal (Correction.tol (divisor u) p) :=
  ⟨(generate f).cost,(generate f).works⟩

end Wide

end UnitaryQFT.Preprocessing.Wired
