import UnitaryQFT.Encoding.Physical
import UnitaryQFT.Quantum.Flags

/-! A local product circuit can be used between calculation and
uncomputation of its inputs. Only the diagonal of its zero block
survives. This applies also to inexact local phases. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
set_option synthInstance.maxSize 1024

variable {X Y B : Type} [Reg X] [Fintype X] [DecidableEq X] [Reg Y] [Fintype Y]
  [DecidableEq Y] [Reg B] [Fintype B] [DecidableEq B] {g a h b : ℕ}

def writeLeft (f : X → Y) : Equiv.Perm (X × Y × B) where
  toFun z := (z.1,(write f (z.1,z.2.1)).2,z.2.2)
  invFun z := (z.1,(write f (z.1,z.2.1)).2,z.2.2)
  left_inv := by
    rintro ⟨x,y,r⟩
    exact Prod.ext rfl (Prod.ext (congrArg Prod.snd (write_involutive f (x,y))) rfl)
  right_inv := by
    rintro ⟨x,y,r⟩
    exact Prod.ext rfl (Prod.ext (congrArg Prod.snd (write_involutive f (x,y))) rfl)

def readback (f : X → Y) (U : Sq (Y × B)) : Sq (X × Y × B) :=
  perm (writeLeft f) * onRight X U * perm (writeLeft f)

theorem readback_cost {f : X → Y} {U : Sq (Y × B)}
    (hf : Gates 3 (move (write f)) g a) (hu : Gates 3 U h b) :
    Gates 3 (readback f U) (g+h+g) (max a b) := by
  have hw : Gates 3 (perm (writeLeft (B := B) f)) g a := by
    have hr : Reversible 3 (write f) g a := hf
    apply ((hr.left B).view (Wiring.assoc _ _ _).symm).permute
    intro z
    rfl
  exact ((hw.mul (hu.right X)).mul hw).mono le_rfl (by omega)

omit [Reg X] [Reg B] in
theorem readback_block (f : X → Y) (U : Sq (Y × B)) (z : B) :
    zeroBlock (init X (zeros Y,z)) (readback f U) =
      diagonal (fun x => zeroBlock (init Y z) U (f x) (f x)) := by
  ext i j
  rw [Taylor.init_entry, readback, ← move_perm, move_col, move_perm,
    LinearQFT.perm_mul, Matrix.diagonal_apply, Taylor.init_entry]
  change onRight X U (i,(write f (i,zeros Y)).2,z) (j,(write f (j,zeros Y)).2,z) = _
  rw [write_zero,write_zero,onRight_apply]
  by_cases hh : i = j <;> simp [hh]

variable {I J O K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K] {s j : ℕ}

/-- Applying the local product on the computed registers and then
uncomputing gives exactly the pointwise contribution before averaging.
All shifts, masks and compensating inputs are included. -/
theorem selected_block (G H : Matrix J I ℤ) (C P : Matrix O J ℤ) (E : Matrix K J ℤ)
    (f : Pair s → ℂ) (U : Sq (Outputs I J K s × B))
    (hu : ∀ y, zeroBlock (init (Outputs I J K s) (zeros B)) U y y =
      localProduct (localGate f) y) (j : ℕ) :
    let S := selected (s := s) (k := j+1) G H C P E
    zeroBlock (init (RandomSource I J O K s (j+1)) (zeros (Outputs I J K s),zeros B))
      (readback S U) =
      diagonal (fun x => ideal x.1.1.1 * localProduct f (S x)) := by
  dsimp only
  rw [readback_block]
  congr 1
  funext x
  rw [hu,selected_product]

end UnitaryQFT.Encoding
