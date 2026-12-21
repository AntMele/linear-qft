import UnitaryQFT.Arguments.Products

/-! A plan with its specification and its gate and space bound. Only the plan is used when generating instructions. -/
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

structure Code (f : A → B) (n : ℕ) where
  plan : Plan A B
  correct : plan.Computes f
  cost : plan.Cost n

namespace Code

@[inline] def weaken (c : Code f n) (he : n ≤ m) : Code f m :=
  ⟨c.plan,c.correct,c.cost.mono he⟩

@[inline] def same (c : Code f n) {v : A → B} (he : ∀ x, f x = v x) : Code v n :=
  ⟨c.plan,(funext he : f = v) ▸ c.correct,c.cost⟩

@[inline] def read {r : Read A B} (hr : Reads r f) (e : Pos B ≃ Fin b) : Code f (6*b) :=
  ⟨Plan.fromRead e r, Plan.read_has hr e,Plan.read_cost e r⟩

@[inline] def both (c : Code f n) (v : Code g m) : Code (fun x => (f x,g x)) (n+m) :=
  ⟨c.plan.pair v.plan,c.correct.pair v.correct,c.cost.pair v.cost⟩

@[inline] def thenDo (c : Code f n) (e : Pos B ≃ Fin b) (v : Code h m) :
    Code (fun x => h (f x)) (b+n+m) :=
  ⟨c.plan.chain e v.plan,c.correct.chain v.correct e,c.cost.chain v.cost e⟩

@[inline] def pre {u : D → A} {r : Read D A} (c : Code f n) (hu : Reads r u)
    (e : Pos A ≃ Fin a) : Code (fun x => f (u x)) (7*a+n) :=
  ((read hu e).thenDo e c).weaken (by omega)

@[inline] def map (c : Code f n) {r : Read B D} (hr : Reads r h)
    (e : Pos B ≃ Fin b) (w : Pos D ≃ Fin d) : Code (fun x => h (f x)) (b+n+6*d) :=
  c.thenDo e (read hr w)

def fixed (x : Bool) (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Code (fun _ : A => x) 6 :=
  read (r:=fun _ => Sum.inl x) (fun _ _ => rfl) boolOrder

@[inline] def wire (i : Pos A) : Code (fun x : A => atBit x i) 6 :=
  read (r:=fun _ => Sum.inr i) (fun _ _ => rfl) boolOrder

end Code

end BitPlans

end UnitaryQFT.Preprocessing.Wired
