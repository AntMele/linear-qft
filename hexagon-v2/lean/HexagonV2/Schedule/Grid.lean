import HexagonV2.Schedule.Bounds
import LinearQFT.Quantum.Tensor

/-!
# Placing a list on one row of a grid

Each row can have an arbitrary layout. We compute the matrix entry
on the entire grid, including all spectator wires.
-/

noncomputable section
namespace HexagonV2.Schedule
open LinearQFT Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing

variable {n m k d t : ℕ} {S T : Finset (Fin n)} {x y : List (Gate n)}
open LinearQFT.Circuit
variable {I : Type} [Fintype I] [DecidableEq I] (e : (I × Fin m) ≃ Fin n)


def row (i : I) : Fin m ↪ Fin n where
  toFun j := e (i,j)
  inj' := fun _ _ h => (Prod.mk.inj (e.injective h)).2

def grid : (I → Precision.Bits m) ≃ Precision.Bits n where
  toFun x j := x (e.symm j).1 (e.symm j).2
  invFun x i j := x (e (i,j))
  left_inv x := by ext; simp
  right_inv x := by ext; simp

omit [Fintype I] [DecidableEq I] in
theorem grid_read (x : I → Precision.Bits m) (i : I) (j : Fin m) :
    grid e x (e (i,j)) = x i j := by simp [grid]

omit [Fintype I] in
theorem row_wires (x : I → Precision.Bits m) (i : I) :
    OnWires (row e i) (fun u => grid e (Function.update x i u)) := by
  constructor
  · intro u j
    rw [show row e i j = e (i,j) by rfl,grid_read,Function.update_self]
  · intro u v k hk
    obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective k
    have ha : a ≠ i := fun h => hk b (by subst a; rfl)
    rw [grid_read,grid_read,Function.update_of_ne ha,Function.update_of_ne ha]

def just (i : I) (U : Sq (Precision.Bits m)) :=
  LinearQFT.parallel (fun j => if j = i then U else 1)

theorem just_entry (i : I) (U : Sq (Precision.Bits m)) (x y : I → Precision.Bits m) :
    just i U x y = if ∀ j, j ≠ i → x j = y j then U (x i) (y i) else 0 := by
  simp only [just,LinearQFT.parallel,of_apply]
  by_cases h : ∀ j, j ≠ i → x j = y j
  · rw [if_pos h,Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      rw [if_neg hj,Matrix.one_apply, if_pos (h j hj)]
    · simp
  · rw [if_neg h]
    push_neg at h
    obtain ⟨j,hj,h⟩ := h
    exact prod_eq_zero (mem_univ j) (by simp [hj,h])

theorem row_correct (i : I) (gs : List (Gate m)) :
    (run (gs.map (Gate.relocate (row e i)))).submatrix (grid e) (grid e) = just i (run gs) := by
  ext x y
  have hh := congrArg (fun M => M (grid e x) (y i)) ((row_wires e y i).list gs)
  dsimp only at hh
  rw [move_col] at hh
  simp only [Function.update_eq_self,Matrix.mul_apply,move,of_apply,
    Equiv.apply_eq_iff_eq,ite_mul,one_mul,zero_mul] at hh
  rw [submatrix_apply,just_entry]
  have h (u : Precision.Bits m) :
      x = Function.update y i u ↔ x i = u ∧ ∀ j, j ≠ i → x j = y j := by
    constructor
    · rintro rfl; simp; intro j hj; exact Function.update_of_ne hj _ _
    · rintro ⟨hu,hy⟩; ext j
      by_cases hj : j = i
      · subst j; simp [hu]
      · simp [hj,hy j hj]
  rw [hh,Finset.sum_eq_single (x i)]
  · simp only [h,true_and]
  · intro j _ hj
    exact if_neg (fun he => hj ((h j).mp he).1.symm)
  · simp

end HexagonV2.Schedule
