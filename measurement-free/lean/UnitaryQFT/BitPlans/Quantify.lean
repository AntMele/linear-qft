import UnitaryQFT.BitPlans.Weights

/-! Checking every index costs one pass through the output bits of the local tests. -/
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

@[inline] def bitAt {r : Read A B} (hr : Reads r f) (j : Pos B) :
    Code (fun x => atBit (f x) j) 6 :=
  read (r:=fun _ => r j) (fun x _ => hr x j) boolOrder

@[inline] def entry {u : A → I → Bool} {r : Read A (I → Bool)}
    (hr : Reads r u) (j : I) : Code (fun x => u x j) 6 :=
  bitAt hr (j,())

@[inline] def vector (i : Index I) {v : I → A → Bool} (p : ∀ j, Code (v j) n) :
    Code (fun x j => v j x) (i.count*(9*n+7)) := gather i boolOrder p

@[inline] def noneSet (i : Index I) {v : I → A → Bool} (p : ∀ j, Code (v j) n) :
    Code (fun x => decide (∀ j, v j x = false)) (i.count*(9*n+34108)+34100) := by
  refine ((vector i p).thenDo (flags i) (allOff i)).weaken ?_
  ring_nf; omega

@[inline] def every (i : Index I) {v : I → A → Bool} (p : ∀ j, Code (v j) n) :
    Code (fun x => decide (∀ j, v j x = true)) (i.count*(9*n+34288)+34100) := by
  refine ((noneSet i (v:=fun j x => !(v j x)) (fun j => (p j).inv)).same
    (v:=fun x => decide (∀ j, v j x = true)) (by intro x; simp)).weaken ?_
  ring_nf; omega

@[inline] def subset (i : Index I) {u v : A → I → Bool} {r t : Read A (I → Bool)}
    (hr : Reads r u) (ht : Reads t v) :
    Code (fun x => decide (∀ j, u x j = true → v x j = true)) (35000*(i.count+1)) := by
  refine ((noneSet i (v:=fun j x => u x j && !v x j) (fun j =>
    (entry hr j).meet (entry ht j).inv)).same (v:=fun x =>
      decide (∀ j, u x j = true → v x j = true)) ?_).weaken (by omega)
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [Bool.and_eq_false_imp]

@[inline] def small (i : Index I) (s t : ℕ) {u : A → I → Bool} {r : Read A (I → Bool)}
    (hr : Reads r u) (hi : i.count < 2 ^ s) :
    Code (fun x => decide (wt (u x) ≤ t)) (34100*(s+1)+i.count*(133*s+8)) := by
  refine ((few i s t hi).pre hr (flags i)).weaken ?_
  ring_nf; omega

end Code

end BitPlans

end UnitaryQFT.Preprocessing.Wired
