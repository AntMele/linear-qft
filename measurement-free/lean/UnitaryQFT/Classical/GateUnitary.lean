import UnitaryQFT.Classical.Gate

/-! Conversely, every instruction list satisfies the original gate
rules on its full set of wires, even on nonzero scratch inputs. -/
noncomputable section
namespace UnitaryQFT.Preprocessing
open LinearQFT LinearQFT.Circuit Matrix

variable {n : ℕ}

private theorem H_eq (i : Fin n) :
    (Gate.H i).matrix = (onLeft hadamard _).submatrix (Equiv.funSplitAt i Bool)
        (Equiv.funSplitAt i Bool) := by
  ext x y
  let e := Equiv.funSplitAt i Bool
  have he : x = Function.update y i (x i) ↔ (e x).2 = (e y).2 := by
    constructor
    · intro h
      funext j
      exact (congrFun h j).trans (Function.update_of_ne j.property _ _)
    · intro h
      funext j
      by_cases hj : j = i
      · rw [hj,Function.update_self]
      · rw [Function.update_of_ne hj]
        exact congrFun h ⟨j,hj⟩
  simp only [Gate.matrix,Matrix.of_apply,submatrix_apply,he]
  exact (onLeft_apply hadamard (x i) (y i) (e x).2 (e y).2).symm

private theorem T_eq (i : Fin n) :
    (Gate.T i).matrix = (onLeft Compiler.T _).submatrix (Equiv.funSplitAt i Bool)
        (Equiv.funSplitAt i Bool) := by
  ext x y
  let e := Equiv.funSplitAt i Bool
  rw [Gate.matrix,submatrix_apply,diagonal_apply]
  change _ = onLeft Compiler.T _ ((e x).1,(e x).2) ((e y).1,(e y).2)
  rw [onLeft_apply,Compiler.T,rotation,diagonal_apply]
  by_cases h : x = y
  · rw [h,if_pos rfl,if_pos rfl,if_pos rfl]; rfl
  · rw [if_neg h]
    by_cases h₂ : (e x).2 = (e y).2
    · rw [if_pos h₂,if_neg (show (e x).1 ≠ (e y).1 from
        fun h₁ => h (e.injective (Prod.ext h₁ h₂)))]
    · rw [if_neg h₂]

private theorem CNOT_alphabet (i j : Fin n) (h : i ≠ j) :
    Alphabet (Gate.CNOT i j h).matrix 1 0 := by
  let k : {r : Fin n // r ≠ i} := ⟨j,Ne.symm h⟩
  let e := ((Equiv.funSplitAt i Bool).trans
    (Equiv.prodCongr (Equiv.refl Bool) (Equiv.funSplitAt k Bool))).trans
      (Equiv.prodAssoc _ _ _).symm
  have he : Wiring e :=
    ((Wiring.split i Bool).trans ((Wiring.refl _).prod (Wiring.split k Bool))).trans
      (Wiring.assoc _ _ _).symm
  have ht (y : Fin n → Bool) :
      e (Function.update y j (y j ^^ y i)) = (cx (e y).1, (e y).2) := by
    apply Prod.ext
    · change (Function.update y j _ i, Function.update y j _ j) = (y i,y j ^^ y i)
      rw [Function.update_of_ne h,Function.update_self]
    · funext r
      exact Function.update_of_ne (show r.val.val ≠ j from
        fun hr => r.property (Subtype.ext hr)) _ _
  have eq : (Gate.CNOT i j h).matrix = (onLeft (perm cx) _).submatrix e e := by
    ext x y
    have hn : x = Function.update y j (y j ^^ y i) ↔
        (e x).1 = cx (e y).1 ∧ (e x).2 = (e y).2 := by
      rw [← e.injective.eq_iff (a:=x),ht,Prod.ext_iff]
    simp only [Gate.matrix, Matrix.of_apply, submatrix_apply,hn]
    change _ = onLeft (perm cx) _ ((e x).1,(e x).2) ((e y).1,(e y).2)
    rw [onLeft_apply,perm,Matrix.of_apply]
    split_ifs <;> first | rfl | tauto
  rw [eq]
  exact (Alphabet.cnot.left _).view he

theorem Gate.alphabet (g : Gate n) : Alphabet g.matrix 1 0 := by
  cases g with
  | H i =>
    rw [H_eq]
    exact (Alphabet.had.left _).view (Wiring.split i Bool)
  | T i =>
    rw [T_eq]
    exact (Alphabet.piOverFour.left _).view (Wiring.split i Bool)
  | CNOT i j h => exact CNOT_alphabet i j h

theorem run_alphabet (l : List (Gate n)) : Alphabet (run l) l.length 0 := by
  induction l with
  | nil => exact .skip
  | cons g gs ih => exact .mul ih g.alphabet

theorem run_iso (l : List (Gate n)) : IsIso (run l) := (run_alphabet l).discrete.iso

end UnitaryQFT.Preprocessing
