import UnitaryQFT.Checks.Lists

/-! The expectation factors into the local and distant experiments. The denominator accounts for one uniform label per active slot. The factor eight in each Taylor argument is accounted for separately. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Checks

open BitPlans BitPlans.Code Order Routing Drawing Multiplicity Sampling
open Distant renaming Counts → Dims
open BitPairs (Streams)
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff


noncomputable section

def pairs (X Y : Streams) (x : Dims p) :=
  Grouped.weight (BitPairs.family p (Dyadic.wordWidth p) X Y) x

theorem separate (X Y : Streams) (x : Dims p) (z : Labels c p) :
    draw X Y x z =
      Panels.evaluation c (Distant.locals x) (ViewBits.extract p X) (ViewBits.extract p Y) z.1 *
        Distant.evaluate (Distant.far x) X Y z.2 := by
  let a := data X x z
  let b := data Y x z
  change (Panels.run true (near a) * Distant.run true (far a)) *
      (Panels.run false (near b) * Distant.run false (far b)) /
      (2:ℂ)^(Panels.amount (Panels.load c (near a))+Distant.amount (far a)) =
    (Panels.run true (near a) * Panels.run false (near b) /
      (2:ℂ)^Panels.amount (Panels.load c (near a))) *
    (Distant.run true (far a) * Distant.run false (far b) /(2:ℂ)^Distant.amount (far a))
  rw [div_mul_div_comm,pow_add,mul_mul_mul_comm]

theorem expected (h : Aligned.Ready c p) {x : Dims p} (hx : degree x ≤ Select.slots p)
    (hf : Distant.fits x = true) (X Y : Streams) :
    avg (draw (c:=c) X Y x) = pairs X Y x / 2^(BitPairs.labelCost p * degree x) := by
  obtain ⟨hl,hr⟩ := (Distant.fits_iff x).mp hf
  let f := Panels.evaluation (d:=Aligned.depthOf p) c (Distant.locals x)
    (ViewBits.extract p X) (ViewBits.extract p Y)
  let v := Distant.evaluate (p:=p) (Distant.far x) X Y
  rw [show draw (c:=c) X Y x = fun z => f z.1 * v z.2 from funext (separate X Y x),Crossing.avg_times]
  unfold f v
  rw [Panels.experiment c h.blocks ((Distant.locals_le x).trans hx),Distant.experiment hr,
    div_mul_div_comm,←pow_add,←mul_add,←(Distant.padding x).mpr hl]
  simp only [ViewBits.restricted]
  exact congrArg (· / (2:ℂ)^(BitPairs.labelCost p * degree x)) (Distant.main_product hl _ _).symm

theorem scaling (X Y : Streams) (x : Dims p) :
    Grouped.weight (Distant.base p X Y) x = 8^degree x * pairs X Y x := by
  simp only [Grouped.weight,Distant.base,Grouped.arguments,mul_pow,prod_mul_distrib,
    prod_pow_eq_pow_sum,degree,pairs]

end

end Checks

end UnitaryQFT.Preprocessing.Wired
