import UnitaryQFT.Payloads.Moment

/-! Compute the average over an arbitrary family of registers by ordering their bits and applying Hadamard gates. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Payloads

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {c : Circuit (A × B)} {f : A × B → ℂ} {b n : ℕ}

def averageOver (e : Pos B ≃ Fin b) (c : Circuit (A × B)) : Circuit A :=
  mean b (packRight e c)

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem over_size (hc : Size c n) (e : Pos B ≃ Fin b) : Size (averageOver e c) (n+9*b) :=
  mean_size (packRight_size hc e)

theorem over_has (hc : Has c (diagonal f)) (e : Pos B ≃ Fin b) :
    Has (averageOver e c) (diagonal fun x => (∑ i, f (x,i)) / 2^b) := by
  let l := Equiv.prodCongr (Equiv.refl A) (word e).symm
  have hh : Has (packRight e c) (diagonal fun x => f (l x)) := by
    convert packRight_has hc e using 1
    ext x y
    change diagonal _ x y = diagonal f (l x) (l y)
    simp [diagonal_apply,l.injective.eq_iff]
  convert mean_has hh using 1
  congr 1
  funext x
  exact congrArg (· / (2:ℂ)^b) (((word e).symm.sum_comp (fun i => f (x,i))).symm)

end Payloads

end UnitaryQFT.Preprocessing.Wired
