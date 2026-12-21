import UnitaryQFT.Payloads.Averaging
import UnitaryQFT.Payloads.Flag
import UnitaryQFT.Arguments.Products

/-! The sign and the product circuit act on the same computed arguments. Uncomputing the arguments and the seed gives the signed mean as a matrix block. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Payloads

section

variable {A B D : Type} [Reg A] [Reg B] [Reg D]

@[inline] def controlsW : Pos (A × (B × D)) ≃ Pos (B × (A × D)) where
  toFun := Sum.elim (fun i => (.inr (.inl i))) (Sum.elim (fun i => (.inl i)) (fun i => (.inr (.inr i))))
  invFun := Sum.elim (fun i => (.inr (.inl i))) (Sum.elim (fun i => (.inl i)) (fun i => (.inr (.inr i))))
  left_inv := by rintro (i|(i|i)) <;> rfl
  right_inv := by rintro (i|(i|i)) <;> rfl

def controls : (B × (A × D)) ≃ (A × (B × D)) where
  toFun z := (z.2.1,(z.1,z.2.2))
  invFun z := (z.2.1,(z.1,z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem controls_read (x : (B × (A × D))) (i : Pos (A × (B × D))) :
    atBit (controls x) i = atBit x (controlsW i) := by
  rcases i with (i|(i|i)) <;> rfl

end

variable {X Y R : Type} [Reg X] [Reg Y] [Reg R]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R]
    {a b d n m : ℕ} (x : Pos X ≃ Fin a) (y : Pos Y ≃ Fin b) (w : Pos R ≃ Fin d)
    {p : Plan R ((Bool × Bool) × Y)} {c : Circuit (X × Y)}
    {u : R → (Bool × Bool) × Y} {f : X × Y → ℂ}


@[inline] def liftPlan (p : Plan R ((Bool × Bool) × Y)) : Plan (X × R) (X × (Bool × Bool) × Y) :=
  (Plan.fromRead (A:=X × R) x (fun i => .inr (Sum.inl i))).pair
    ((Plan.fromRead (A:=X × R) w (fun i => .inr (Sum.inr i))).chain w p)

@[inline] def signed (p : Plan R ((Bool × Bool) × Y)) (c : Circuit (X × Y)) : Circuit X :=
  averageOver w ((liftPlan x w p).use (joinOrder x (joinOrder Code.bitsTwo y))
    (view (applyFlag c) controlsW))

def signedCost (a b d n m : ℕ) :=
  9*(6*a+(d+6*d+n))+(m+513)+(a+(2+b))+9*d

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R] in
theorem signed_size (hp : p.Cost n) (hc : Size c m) :
    Size (signed x y w p c) (signedCost a b d n m) := by
  apply over_size
  apply Plan.use_size
  · exact (Plan.read_cost x leftRead).pair ((Plan.read_cost w rightRead).chain hp w)
  · exact (applyFlag_size hc).view _

theorem signed_has (hp : p.Computes u) (hc : Has c (diagonal f)) :
    Has (signed x y w p c)
      (diagonal fun z => (∑ v, act (fun r => f (z,r)) (u v)) / 2^d) := by
  have hh : (liftPlan x w p).Computes (fun z => (z.1,u z.2)) :=
    (Plan.read_has (reads_left X R) x).pair ((Plan.read_has (reads_right X R) w).chain hp w)
  have he := Arguments.reindex (applyFlag_has hc) controls controlsW controls_read
  exact over_has (hh.diag he (joinOrder x (joinOrder Code.bitsTwo y))) w

end Payloads

end UnitaryQFT.Preprocessing.Wired
