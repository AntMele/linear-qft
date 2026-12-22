import UnitaryQFT.Wide.Generate
import UnitaryQFT.Layer.Generate

/-! Relabel the output wires without changing the order of the input wires. The inverse relabelling clears the first register, and two copies return the answer to it. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Words

open Twirl Layer Outer Calibration
variable {A B D I : Type} {m n p a b w h s k r g j : ℕ} {d e : ℝ}

variable [Reg A] [Reg B] [Reg D] [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]

def exchange (A : Type) [Reg A] : Pos (A × A) ≃ Pos (A × A) :=
  Equiv.sumComm (Pos A) (Pos A)

def fromRight (e : Pos A ≃ Fin n) (r : Read A A) :=
  view (copy e r) (exchange A)

omit [Fintype A] [DecidableEq A] in
theorem fromRight_size (e : Pos A ≃ Fin n) (r : Read A A) :
    Size (fromRight e r) (6*n) := (copy_size e r).view _

theorem fromRight_ok (e : Pos A ≃ Fin n) {r : Read A A} {f : A → A} (h : Reads r f) :
    Has (fromRight e r) (move (fun z => (xorSubset univ z.1 (f z.2),z.2))) :=
  (h.copy e).viewMove (Equiv.prodComm _ _) _ (by rintro x (i|i) <;> rfl)

def shuffle (e : Pos A ≃ Fin n) (r t : Read A A) :=
  hide e (seq (seq (seq (copy e r) (fromRight e t)) (fromRight e (readsId A)))
    (copy e (readsId A)))

omit [Fintype A] [DecidableEq A] in
theorem shuffle_size (e : Pos A ≃ Fin n) (r t : Read A A) :
    Size (shuffle e r t) (25*n) :=
  (((((copy_size e r).seq (fromRight_size e t)).seq (fromRight_size e (readsId A))).seq
    (copy_size e (readsId A))).hide e).mono (by omega)

theorem shuffle_ok (e : Pos A ≃ Fin n) {r t : Read A A} {f u : A → A}
    (hr : Reads r f) (ht : Reads t u) (hf : Function.LeftInverse u f) :
    Has (shuffle e r t) (move f) := by
  let c := (hr.copy e).thenMove (fromRight_ok e ht)
  let a := (c.thenMove (fromRight_ok e (reads_id A))).thenMove ((reads_id A).copy e)
  refine a.hideMove e ?_
  intro x
  simp only [id_eq,xorSubset_zero,hf x,xorSubset_again]

end Words

end UnitaryQFT.Preprocessing.Wired
