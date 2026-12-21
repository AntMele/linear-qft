import UnitaryQFT.Classical.SeedStep
import UnitaryQFT.Classical.SeedCost
import UnitaryQFT.Classical.Dyadic

/-! Classical simulation of a seed circuit, Appendix G. For the entry
at row x and column y we follow each successor of y through the remaining
list. Every branch with d gates left returns four integers with common
denominator 2^d. A gate of weight one doubles the numerator to maintain
that invariant. Only the correctness theorem uses complex numbers. -/
namespace UnitaryQFT.Preprocessing.Seed
open LinearQFT Matrix Exact
variable {n : ℕ}

structure Result where
  num : Coeff
  cost : ℕ
  deriving Repr

def same (x y : Fin n → Bool) : Bool :=
  (List.finRange n).all fun i => x i == y i

theorem same_iff (x y : Fin n → Bool) : same x y = true ↔ x = y := by
  simp [same,funext_iff]

/-- The extra cost counter records the charges for the nodes that
the recursion visits. It is independent of the requested entry. -/
def simulate : List (Gate n) → (Fin n → Bool) → (Fin n → Bool) → Result
  | [], x, y => ⟨if same x y then Coeff.one else Coeff.zero, charge n 0 4 0⟩
  | .H i :: gs, x, y =>
    let a := simulate gs x (Function.update y i false)
    let b := simulate gs x (Function.update y i true)
    ⟨(a.num.add (if y i then b.num.neg else b.num)).times Coeff.H,
      fee (.H i) (gs.length+1) + a.cost + b.cost⟩
  | .T i :: gs, x, y =>
    let a := simulate gs x y
    ⟨if y i then a.num.times Coeff.T else a.num.scale 1,
      fee (.T i) (gs.length+1) + a.cost⟩
  | .CNOT i j h :: gs, x, y =>
    let a := simulate gs x (Function.update y j (y j ^^ y i))
    ⟨a.num.scale 1, fee (.CNOT i j h) (gs.length+1) + a.cost⟩

def eval (gs : List (Gate n)) (x y : Fin n → Bool) : Coeff := (simulate gs x y).num

theorem cost (gs : List (Gate n)) (x y : Fin n → Bool) :
    (simulate gs x y).cost = work gs := by
  induction gs generalizing y with
  | nil => rfl
  | cons g gs ih => cases g <;> simp [simulate,work,branches,ih,two_mul,add_assoc]

theorem correct (gs : List (Gate n)) (x y : Fin n → Bool) :
    (eval gs x y).val gs.length = run gs x y := by
  unfold eval
  induction gs generalizing y with
  | nil =>
    by_cases h : x = y <;>
      simp [simulate,same_iff,Coeff.val_zero,Coeff.val_one,run,Matrix.one_apply,h]
  | cons g gs ih =>
    cases g with
    | H i =>
      rw [had_step]
      cases hi : y i <;>
        simp only [simulate,hi,List.length_cons,Bool.false_eq_true,if_false,if_true,
          Coeff.val_times,Coeff.val_add,Coeff.val_neg,Coeff.val_H,ih] <;> simp [sc]
    | T i =>
      rw [phase_step]
      cases hi : y i <;>
        simp [simulate,hi,Coeff.val_times,Coeff.val_scale_one,Coeff.val_T,ih]
    | CNOT i j h => simp [simulate,cnot_step,Coeff.val_scale_one,ih]

/-- Every intermediate numerator has at most 4d+1 magnitude bits per
coordinate when the corresponding suffix has length d. -/
theorem small (gs : List (Gate n)) (x y : Fin n → Bool) :
    (eval gs x y).Small (4*gs.length) := by
  unfold eval
  induction gs generalizing y with
  | nil =>
    simp only [simulate,List.length_nil,mul_zero]
    split <;> first | exact Coeff.small_one | exact Coeff.small_zero
  | cons g gs ih =>
    cases g with
    | H i =>
      simp only [simulate,List.length_cons]
      have hb := ih (Function.update y i true)
      split
      · exact (((ih _).add hb.neg).times Coeff.small_H).mono (by omega)
      · exact (((ih _).add hb).times Coeff.small_H).mono (by omega)
    | T i =>
      simp only [simulate,List.length_cons]
      split
      · exact ((ih _).times Coeff.small_T).mono (by omega)
      · exact ((ih _).scale 1).mono (by omega)
    | CNOT i j h =>
      simp only [simulate,List.length_cons]
      exact ((ih _).scale 1).mono (by omega)

end UnitaryQFT.Preprocessing.Seed
