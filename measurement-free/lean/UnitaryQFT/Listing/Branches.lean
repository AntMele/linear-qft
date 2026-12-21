import UnitaryQFT.Listing.Control
import UnitaryQFT.Listing.Frame

/-! Control preserves the joint error, including the relative phase.
An extra wire suffices for all controlled gates together. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
namespace Control
variable {n : ℕ} {a b c : Fin n} {l : List (Gate n)}

variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq D] {N : ℕ}

omit [Fintype A] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D] in
theorem branch_product (g : Bool → Op B D) (f : Bool → Op A B) :
    branches g * branches f = branches (fun c => g c * f c) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, branches_apply, mul_ite, mul_zero,
    ← Finset.ite_sum_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : i = j <;> simp [h]

omit [Fintype A] [Fintype B] [DecidableEq A] in
theorem parallel_move (f : A → B) :
    move (Prod.map (id : Bool → Bool) f) = branches (fun _ => move f) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j <;> simp [h,move,branches_apply]

theorem controlled_moves (x : A → B) (U : Sq A) (V : Sq B) {d : ℝ} (hd : 0 ≤ d)
    (h : Near (V * move x) (move x * U) d) :
    let M := move (Prod.map (id : Bool → Bool) x)
    Near (ctrl V * M) (M * ctrl U) d := by
  dsimp only
  rw [parallel_move,ctrl,ctrl,branch_product,branch_product]
  apply branches_near hd
  intro b
  cases b
  · simp only [Bool.false_eq_true,if_false,Matrix.one_mul,Matrix.mul_one]
    exact (near_self _).mono hd
  · exact h

theorem unique {p : Site n N} {f : Bool → State n → State N} (h : Uses p f) :
    Function.Injective (Function.uncurry f) := by
  rintro ⟨b,x⟩ ⟨c,y⟩ he
  refine Prod.ext ?_ ?_
  · exact (h.flag b x).symm.trans ((congrFun he _).trans (h.flag c y))
  · funext j
    exact ((h.data b).read x j).symm.trans ((congrFun he _).trans ((h.data c).read y j))

theorem controlled {p : Site n N} {f : Bool → State n → State N}
    (h : Uses p f) {x : A → State n} {U : Sq A} {d : ℝ} (hd : 0 ≤ d)
    (hu : Acts l x x U d) :
    let y (z : Bool × A) := f z.1 (x z.2)
    Acts (compile p l) y y (ctrl U) d := by
  have hh := post (iso_of_injective (unique h)) (controlled_moves x U (run l) hd hu)
  rw [←Matrix.mul_assoc,←compiled p h, Matrix.mul_assoc,
    move_mul,←Matrix.mul_assoc (move (Function.uncurry f)),move_mul] at hh
  exact hh

end Control
end UnitaryQFT.Preprocessing.Listing
