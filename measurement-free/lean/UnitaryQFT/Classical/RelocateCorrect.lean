import UnitaryQFT.Classical.Relocate
import UnitaryQFT.Classical.SeedStep

/-! The two wire sets need not be contiguous. The relation below allows
every assignment to the untouched wires. Linearity gives the same
conclusion on states entangled with the remaining registers. -/
namespace UnitaryQFT.Preprocessing
open Matrix LinearQFT LinearQFT.Circuit
variable {n N : ℕ} {e : Fin n ↪ Fin N}
  {f : (Fin n → Bool) → (Fin N → Bool)}

structure OnWires (e : Fin n ↪ Fin N) (f : (Fin n → Bool) → (Fin N → Bool)) : Prop where
  read : ∀ x i, f x (e i) = x i
  extra : ∀ x y k, (∀ i, e i ≠ k) → f x k = f y k

namespace OnWires

theorem update (h : OnWires e f) (y : Fin n → Bool) (i : Fin n) (b : Bool) :
    f (Function.update y i b) = Function.update (f y) (e i) b := by
  funext k
  by_cases hk : ∃ j, e j = k
  · obtain ⟨j,rfl⟩ := hk
    by_cases hj : j = i
    · subst j
      rw [h.read, Function.update_self, Function.update_self]
    · simp [Function.update_of_ne hj,Function.update_of_ne (e.injective.ne hj),h.read]
  · have hh := not_exists.mp hk
    rw [Function.update_of_ne (Ne.symm (hh i)),h.extra _ y k hh]

theorem one (h : OnWires e f) (g : Gate n) :
    (g.relocate e).matrix * move f = move f * g.matrix := by
  ext x y
  rw [move_col]
  cases g with
  | H i =>
    simp only [Gate.relocate,Seed.had_column, Matrix.mul_apply,mul_add,Finset.sum_add_distrib,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,h.read]
    simp [move, h.update, ite_mul]
    split_ifs <;> simp_all
  | T i =>
    rw [Gate.relocate,Gate.matrix,Gate.matrix,Matrix.mul_diagonal]
    by_cases hx : x = f y
    · subst x
      simp [move,h.read]
    · simp [move,hx]
  | CNOT i j hij =>
    simp [Gate.relocate,Gate.matrix, Matrix.mul_apply,h.read,move,h.update]

theorem list (h : OnWires e f) (gs : List (Gate n)) :
    run (gs.map (Gate.relocate e)) * move f = move f * run gs := by
  induction gs with
  | nil => simp [run]
  | cons g gs ih =>
    rw [List.map_cons, run, Matrix.mul_assoc, h.one,
      ← Matrix.mul_assoc, ih, Matrix.mul_assoc, run]

theorem backward (h : OnWires e f) (gs : List (Gate n)) :
    run ((Binary.backwards gs).map (Gate.relocate e)) * move f = move f * (run gs)ᴴ := by
  rw [h.list,Binary.backwards_correct]

end OnWires
end UnitaryQFT.Preprocessing
