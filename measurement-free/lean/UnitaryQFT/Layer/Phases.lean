import UnitaryQFT.Layer.Rows

/-! Both product phases in the parallel shift average use the same subword generator. In the output phase we reverse its gates. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Layer

open Twirl
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {c t : Circuit A} {U X Y : Sq A} {a b k n p r s w g : ℕ} {d e : ℝ}

open Shifts

variable {v : Circuit (Batch.Input (Fin r) s)}

def pairs (v : Circuit (Batch.Input (Fin r) s)) :=
  view v (sep r (Word s) (Word s))

def first (v : Circuit (Batch.Input (Fin r) s)) (B : Type) [Reg B] :=
  rowView (rowLeft (pairs v) (B × Word s)) (before s B)

def last (v : Circuit (Batch.Input (Fin r) s)) (B : Type) [Reg B] :=
  rowView (rowLeft (adj (pairs v)) (B × Word s)) (after s B)

theorem sizes (hv : Size v g) (B : Type) [Reg B] :
    Size (first v B) g ∧ Size (last v B) (7*g) :=
  ⟨(((hv.view _).left _).view _).view _,(((hv.view _).adj.left _).view _).view _⟩

theorem pairs_close (hv : Close v (productLayer s r) d) :
    Close (pairs v) (copies r (phasePair (full s))) d := by
  rw [pair_array]
  exact hv.view (separate r (Word s) (Word s)) _ (by rintro x (i|i) <;> rfl)

theorem phases (hv : Close v (productLayer s r) d) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    Close (first v B) (copies r (inputPhase (full s) B)) d ∧
    Close (last v B) (copies r (outputPhase (full s) B)) d := by
  have ha := pairs_close hv
  have hb := ha.adj
  rw [← copies_adjoint] at hb
  rw [inputPhase_eq,outputPhase_eq]
  exact ⟨rowView_has (rowLeft_has ha _) (inputView s B) (before s B)
    (by rintro x ((i|i)|(i|i)) <;> rfl),
    rowView_has (rowLeft_has hb _) (outputView s B) (after s B)
      (by rintro x ((i|i)|(i|i)) <;> rfl)⟩

theorem exact_rows (h : Has c X) (r : ℕ) :
    Close (repeatAt r c) (copies r X) 0 :=
  Layer.exact (repeat_has h r)

theorem step {a b : Circuit (Fin r → A)} (ha : Close a (copies r X) d)
    (hb : Close b (copies r Y) e) (h : IsIso X) :
    Close (seq a b) (copies r (Y*X)) (d+e) := by
  rw [copies_mul]
  exact ha.seq hb (iso_op_le (copies_iso r h))

theorem reverse {a : Circuit (Fin r → A)} (ha : Close a (copies r X) d) :
    Close (adj a) (copies r Xᴴ) d := by
  rw [copies_adjoint]
  exact ha.adj

end Layer

end UnitaryQFT.Preprocessing.Wired
