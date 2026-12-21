import UnitaryQFT.BitPlans.Addition

/-! Use a subtraction into a fresh zero register for additive inversion. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace BitPlans

variable {A B D I : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [Fintype I] [DecidableEq I]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {a b d n m k s : ℕ} {f : A → B} {g : A → D} {h : B → D}

namespace Code

def negation (s : ℕ) : Code (fun z : Word s => -z) (546*s+7) := by
  refine ⟨Plan.clean (subtract s),?_,(Plan.clean_cost (subtract_size s)).mono (by omega)⟩
  apply Plan.clean_has (subtract_has s)
  intro x
  simp

@[inline] def minus {u v : A → Word s} (p : Code u n) (q : Code v m) :
    Code (fun x => u x-v x) (n+m+824*s+9) :=
  ((p.plus (q.thenDo (wordOrder s) (negation s))).same (v:=fun x => u x-v x)
    (by intro x; exact (sub_eq_add_neg (u x) (v x)).symm)).weaken (by omega)

end Code

end BitPlans

end UnitaryQFT.Preprocessing.Wired
