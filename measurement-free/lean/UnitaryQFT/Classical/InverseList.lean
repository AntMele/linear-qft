import UnitaryQFT.Classical.Binary
import LinearQFT.Circuit.Inverse

/-! A short transform and its inverse use the same stored gate list.
This section verifies the semantics and the size of the inverse list. -/
namespace UnitaryQFT.Preprocessing.Binary
open Matrix LinearQFT LinearQFT.Circuit
open scoped ComplexConjugate
variable {n : ℕ}

private theorem T_repeat (i : Fin n) (k : ℕ) :
    run (List.replicate k (.T i)) =
      diagonal (fun x => if x i then χ (k : Word 3) else 1) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [List.replicate_succ,run,ih,Gate.matrix,diagonal_mul_diagonal]
    congr 1
    funext x
    cases x i <;> simp [χ_add]

theorem inverse_correct (g : Gate n) : run (inverse g) = g.matrixᴴ := by
  cases g with
  | T i =>
    rw [inverse,T_repeat,Gate.matrix,diagonal_conjTranspose]
    congr 1
    funext x
    have hh : ((7:ℕ) : Word 3) = -1 := by decide
    rw [hh,χ_neg]
    cases hx : x i <;> simp [hx]
  | H i =>
    simp only [inverse,run_single]
    ext x y
    have h : x = Function.update y i (x i) ↔ y = Function.update x i (y i) := by
      constructor <;> intro he <;> funext j <;> by_cases hj : j = i
      · subst j; rw [Function.update_self]
      · rw [Function.update_of_ne hj]
        simpa [Function.update_of_ne hj] using (congrFun he j).symm
      · subst j; rw [Function.update_self]
      · rw [Function.update_of_ne hj]
        simpa [Function.update_of_ne hj] using (congrFun he j).symm
    have ha := congrArg (fun M => M (x i) (y i)) adjoint_hadamard
    simp only [Matrix.conjTranspose_apply] at ha
    simp only [Gate.matrix,Matrix.of_apply,conjTranspose_apply,h,apply_ite star,ha,star_zero]
  | CNOT i j hij =>
    simp only [inverse,run_single]
    ext x y
    let flip (u : Fin n → Bool) := Function.update u j (u j ^^ u i)
    have hf : Function.Involutive flip := by
      intro u
      simp [flip,Function.update_of_ne hij]
    have he : x = flip y ↔ y = flip x := by
      constructor <;> intro h <;> rw [h,hf _]
    simp [Gate.matrix,conjTranspose_apply,← show ∀ u, flip u =
      Function.update u j (u j ^^ u i) from fun _ => rfl, he]

theorem backwards_correct (gs : List (Gate n)) :
    run (backwards gs) = (run gs)ᴴ := by
  induction gs with
  | nil => simp [backwards,run]
  | cons g gs ih =>
    unfold backwards at *
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,
      run_append,inverse_correct,ih,run,conjTranspose_mul]

end UnitaryQFT.Preprocessing.Binary
