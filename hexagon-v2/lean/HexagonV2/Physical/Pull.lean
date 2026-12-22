import HexagonV2.Physical.Block

/-!
# Computing a register, applying a block and uncomputing
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

omit [Reg A] [Reg B] [DecidableEq A] [Fintype A] in
theorem entry_pull (M : Sq B) (f : A → B) (i j : A) :
    ((move f)ᴴ * M * move f) i j = M (f i) (f j) := by
  rw [move_col]
  simp [Matrix.mul_apply,conjTranspose_apply,move,ite_mul]

theorem Computes.pull {f : A → B} {M : Sq (A × B)} (hf : Computes f g d)
    (hM : Builds M h t) :
    let j := fun x => (x,f x)
    Builds (M.submatrix j j) (145*g+h) (64*d+72+t) := by
  intro j
  have p := hf.clean.builds
  have q := (p.seq hM).seq p.adjoint
  rw [← Matrix.mul_assoc] at q
  convert q.hide.mono (a:=145*g+h) (b:=64*d+72+t) (by have := hf.width_le; omega) (by omega) using 1
  ext x y
  rw [submatrix_apply,submatrix_apply,entry_pull,toggle_zero,toggle_zero]

end HexagonV2.Physical
