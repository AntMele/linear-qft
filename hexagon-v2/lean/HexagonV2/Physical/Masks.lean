import HexagonV2.Physical.Block

/-!
# Zero-block tests with any number of output flags
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

theorem Computes.test {f : A → B} (h : Computes f g d)
    (k : A → Prop) [DecidablePred k] (he : ∀ x, f x = zeros B ↔ k x) :
    Builds (diagonal (fun x => if k x then (1:ℂ) else 0)) (19*g) (8*d+9) := by
  convert h.clean.builds.hide.mono (by have := h.width_le; omega : 18*g+width B ≤ 19*g) le_rfl using 1
  ext i j
  by_cases hh : i=j
  · subst i
    have hu := he j
    rw [diagonal_apply_eq,Matrix.submatrix_apply]
    simp only [move,of_apply,toggle_zero,Prod.mk.injEq,true_and]
    simp [← hu,eq_comm]
  · simp [move,toggle_zero,hh]

theorem Computes.flag_test {f : A → Bool} (h : Computes f g d)
    (k : A → Prop) [DecidablePred k] (he : ∀ x, f x = false ↔ k x) :
    Builds (diagonal (fun x => if k x then (1:ℂ) else 0)) (19*g) (8*d+9) :=
  h.test k he

end HexagonV2.Physical
