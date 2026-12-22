import UnitaryQFT.Layer.Rows

/-! Relabel the two work registers of each row as one word, preserving the initialized block exactly. -/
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

def packing (A : Type) [Reg A] (l : Pos B ≃ Fin b) (h : Pos D ≃ Fin w) :
    Pos ((A × B) × D) ≃ Pos (A × Word (b+w)) :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (joinOrder l h))

noncomputable def reshape (A : Type) (l : Pos B ≃ Fin b) (h : Pos D ≃ Fin w) :
    A × Word (b+w) ≃ (A × B) × D :=
  (Equiv.prodCongr (Equiv.refl A) (word (joinOrder l h)).symm).trans
    (Equiv.prodAssoc _ _ _).symm

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] in
theorem pack_ok (l : Pos B ≃ Fin b) (h : Pos D ≃ Fin w) (x : A × Word (b+w))
    (i : Pos ((A × B) × D)) : atBit (reshape A l h x) i = atBit x (packing A l h i) := by
  let e := joinOrder l h
  have he (j : Pos (B × D)) : atBit ((word e).symm x.2) j = bit x.2 (e j).val := by
    simpa only [Equiv.symm_apply_apply,Equiv.apply_symm_apply] using
      (word_read e ((word e).symm x.2) (e j)).symm
  rcases i with ((i|i)|i)
  · rfl
  · exact he (.inl i)
  · exact he (.inr i)

noncomputable def packed (M : Sq ((A × B) × D)) (l : Pos B ≃ Fin b) (h : Pos D ≃ Fin w) :=
  M.submatrix (reshape A l h) (reshape A l h)

variable {M : Sq ((A × B) × D)} (l : Pos B ≃ Fin b) (h : Pos D ≃ Fin w)

omit [Reg A] in
theorem block (M : Sq ((A × B) × D)) :
    zeroBlock (init A (zeros (Word (b+w)))) (packed M l h) =
    zeroBlock (init A (zeros B)) (zeroBlock (init (A × B) (zeros D)) M) := by
  have he (x : A) : reshape A l h (x,zeros _) = ((x,zeros B),zeros D) := by
    change ((x,((word (joinOrder l h)).symm (zeros _)).1),
      ((word (joinOrder l h)).symm (zeros _)).2) = _
    rw [unpack_zero,zeros_prod]
  ext x y
  rw [read_block,read_block,read_block,packed,submatrix_apply,he,he]

theorem pack_close {v : Circuit (Fin r → (A × B) × D)} (hv : Close v (copies r M) d) :
    Close (rowView v (packing A l h)) (copies r (packed M l h)) d :=
  rowView_has hv _ _ (pack_ok _ _)

end Layer

end UnitaryQFT.Preprocessing.Wired
