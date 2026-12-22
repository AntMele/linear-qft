import UnitaryQFT.Drawing.Diagonal

/-! Use a reversible bit computation to select one of two diagonal blocks. Averaging over a fresh bit gives their arithmetic mean. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Drawing

open BitPlans BitPlans.Code Strips Gather Replicate Digits Sampling
variable {A B D I : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {m n b a d i k p w g s t j h : ℕ}


namespace Block

variable {f v : A → ℂ} {b : A → Bool}

def test (h : Code b n) : Block (fun z => if b z then 1 else 0) (9*n+810) := by
  let c := (h.inv.both (fixed false A)).both (fixed false A)
  refine ((flags _ c).same ?_).bound (by omega)
  intro x
  cases b x <;> simp [Series.flagAmp,Encoding.sign]

def sign (h : Code b n) : Block (fun z => if b z then -1 else 1) (9*n+630) := by
  let c := ((fixed false A).both h).both (fixed false A)
  refine ((flags _ c).same ?_).bound (by omega)
  intro x
  cases b x <;> simp [Series.flagAmp,Encoding.sign]

@[inline] def guard (x : Block f g) (e : Pos A ≃ Fin a) (h : Code b n) :
    Block (fun z => if b z then f z else 1) (76*g+608*(9*n+630)+26) :=
  ⟨whenSet e (sign h).circuit x.circuit, whenSet_has (sign h).works x.works e,
    whenSet_size (sign h).cost x.cost e⟩

@[inline] def choose (e : Pos A ≃ Fin a) (h : Code b n) (x : Block f g) (y : Block v m) :
    Block (fun z => if b z then f z else v z)
      (76*(g+m)+11000*n+880000) := by
  refine (((x.guard e h).prod (y.guard e h.inv)).same ?_).bound (by omega)
  intro z
  cases b z <;> simp

def parity (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Code (@Prod.snd A Bool) 6 :=
  Code.read (f:=@Prod.snd A Bool) (r:=fun j => Sum.inr (Sum.inr j)) (fun _ _ => rfl) boolOrder

@[inline] def onFirst (x : Block f g) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    Block (fun z : A × B => f z.1) g :=
  ⟨left x.circuit B,x.works.leftD B,x.cost.left B⟩

@[inline] def onSecond (x : Block f g) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    Block (fun z : B × A => f z.2) g :=
  ⟨right x.circuit B,x.works.rightD B,x.cost.right B⟩

@[inline] def midpoint (e : Pos A ≃ Fin a) (x : Block f g) (y : Block v m) :
    Block (fun z => (f z+v z)/2) (76*(g+m)+950000) := by
  let c := choose (joinOrder e boolOrder) (parity A) (onFirst x Bool) (onFirst y Bool)
  refine ((average c boolOrder).same ?_).bound (by omega)
  intro z
  simp [Sampling.avg]

def none (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Block (fun _ : A => 0) 864 :=
  (test (fixed false A)).same fun _ => rfl

def one (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Block (fun _ : A => 1) 864 :=
  (test (fixed true A)).same fun _ => rfl

end Block

end Drawing

end UnitaryQFT.Preprocessing.Wired
