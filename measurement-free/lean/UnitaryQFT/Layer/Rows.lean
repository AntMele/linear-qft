import UnitaryQFT.Layer.Shift
import UnitaryQFT.Layer.Repeat

/-! Separate two arrays, change the layout in every row, and take independent zero blocks. These operations preserve the full layer error. -/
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

def groupWires (r : ℕ) (X Y : Type) :
    ((Fin r × X) ⊕ (Fin r × Y)) ≃ (Fin r × (X ⊕ Y)) where
  toFun
    | .inl (i,j) => (i,.inl j)
    | .inr (i,j) => (i,.inr j)
  invFun
    | (i,.inl j) => .inl (i,j)
    | (i,.inr j) => .inr (i,j)
  left_inv := by rintro (j|j) <;> rfl
  right_inv := by rintro ⟨i,(j|j)⟩ <;> rfl

abbrev sep (r : ℕ) (A B : Type) [Reg A] [Reg B] :
    Pos ((Fin r → A) × (Fin r → B)) ≃ Pos (Fin r → A × B) := groupWires r (Pos A) (Pos B)

variable {u : Circuit (Fin r → A)}

@[inline] def rowView (u : Circuit (Fin r → A)) (e : Pos A ≃ Pos B) :=
  view u (B:=Fin r → B) (Equiv.prodCongr (Equiv.refl _) e)

@[inline] def rowLeft (u : Circuit (Fin r → A)) (B : Type) [Reg B] :=
  view (left u (Fin r → B)) (sep r A B)

@[inline] def rowHide (v : Circuit (Fin r → A × B)) (e : Pos B ≃ Fin b) :=
  hide (arrOrder (Equiv.refl _) e) (view v (sep r A B).symm)

theorem rowView_has (hu : Close u (copies r X) d) (v : B ≃ A) (e : Pos A ≃ Pos B)
    (hr : ∀ x i, atBit (v x) i = atBit x (e i)) :
    Close (rowView u e) (copies r (X.submatrix v v)) d :=
  hu.view (Equiv.piCongrRight (fun _ => v)) _
    (by rintro x ⟨i,j⟩;exact hr (x i) j)

theorem rowLeft_has (hu : Close u (copies r X) d) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    Close (rowLeft u B) (copies r (onLeft X B)) d := by
  rw [copies_left]
  exact (hu.left _).view (separate r A B) (sep r A B) (by rintro x (i|i) <;> rfl)

theorem rowHide_has {v : Circuit (Fin r → A × B)} {M : Sq (A × B)}
    (hv : Close v (copies r M) d) (e : Pos B ≃ Fin b) :
    Close (rowHide v e) (copies r (zeroBlock (init A (zeros B)) M)) d := by
  have hh := hv.view (separate r A B).symm (sep r A B).symm
    (by rintro x ⟨j,(i|i)⟩ <;> rfl)
  convert hh.hide (arrOrder (Equiv.refl _) e) using 1
  ext x y
  rw [read_block,submatrix_apply,zeros_array]
  simp only [copies, parallel, of_apply, separate, Equiv.coe_fn_symm_mk, read_block]

end Layer

end UnitaryQFT.Preprocessing.Wired
