import LinearQFT.Quantum.Composition

/-! Changes of coordinates, disjoint registers and diagonal phase gates. -/

noncomputable section
namespace LinearQFT
open Matrix Finset

variable {A B C D : Type} {d : ℝ}

section
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem IsIso.coords {U : Op A B} (h : IsIso U) (out : D ≃ B) (inp : C ≃ A) :
    IsIso (U.submatrix out inp) := by
  intro x
  rw [submatrix_mulVec_equiv, Function.comp_def, len_reindex, h, Function.comp_def, len_reindex]

theorem Near.coords {U V : Op A B} (h : Near U V d) (out : D ≃ B) (inp : C ≃ A) :
    Near (U.submatrix out inp) (V.submatrix out inp) d := by
  intro x
  change len ((U-V).submatrix out inp *ᵥ x) ≤ _
  rw [submatrix_mulVec_equiv, Function.comp_def, len_reindex]
  simpa only [Function.comp_def, len_reindex] using h (x ∘ inp.symm)

end

def onRight (A : Type) [DecidableEq A] (U : Op B C) : Op (A × B) (A × C) :=
  (onLeft U A).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

theorem onRight_apply [DecidableEq A] (U : Op B C) (i j : A) (y : C) (x : B) :
    onRight A U (i,y) (j,x) = if i = j then U y x else 0 := onLeft_apply U y x i j

theorem IsIso.onRight [Fintype B] [Fintype C] {U : Op B C} (h : IsIso U) (A : Type)
    [Fintype A] [DecidableEq A] : IsIso (LinearQFT.onRight A U) :=
  (h.onLeft A).coords (Equiv.prodComm _ _) (Equiv.prodComm _ _)

theorem Near.onRight [Fintype B] [Fintype C] {U V : Op B C} (h : Near U V d) (hd : 0 ≤ d)
    (A : Type) [Fintype A] [DecidableEq A] :
    Near (LinearQFT.onRight A U) (LinearQFT.onRight A V) d :=
  (h.onLeft hd A).coords (Equiv.prodComm _ _) (Equiv.prodComm _ _)

section
variable [Fintype A] [DecidableEq A]

theorem diag_vec (f : A → ℂ) (x : Ket A) (i : A) :
    (diagonal f *ᵥ x) i = f i * x i := by
  simp [mulVec, dotProduct, diagonal_apply, ite_mul]

theorem diagonal_iso {f : A → ℂ} (h : ∀ i, ‖f i‖ = 1) : IsIso (diagonal f) := by
  intro x
  apply len_eq_of_sq
  simp only [len_sq, diag_vec, norm_mul, h, one_mul]

theorem diagonal_near {f g : A → ℂ} (hd : 0 ≤ d) (h : ∀ i, ‖f i - g i‖ ≤ d) :
    Near (diagonal f) (diagonal g) d := by
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg hd (len_nonneg _))
  rw [sub_mulVec, len_sq, mul_pow, len_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.sub_apply, diag_vec, diag_vec, ← sub_mul, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h i) 2) (sq_nonneg _)

theorem iso_one : IsIso (1 : Sq A) := fun x => by rw [one_mulVec]

end

section
variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- First transform the left register, then apply a jointly controlled phase,
then transform the right register. -/
def splitOp (U : Sq A) (f : A → B → ℂ) (V : Sq B) : Sq (A × B) :=
  onRight A V * (diagonal (Function.uncurry f) * onLeft U B)

theorem splitOp_apply (U : Sq A) (f : A → B → ℂ) (V : Sq B) (i j : A) (x y : B) :
    splitOp U f V (i,x) (j,y) = V x y * (f i y * U i j) := by
  rw [splitOp, Matrix.mul_apply]
  simp [Fintype.sum_prod_type, onRight_apply, diagonal_mul, onLeft_apply, ite_mul, mul_ite]

theorem split_iso {U : Sq A} {f : A → B → ℂ} {V : Sq B} (hU : IsIso U)
    (hf : ∀ i y, ‖f i y‖ = 1) (hV : IsIso V) : IsIso (splitOp U f V) :=
  (hV.onRight A).mul ((diagonal_iso (f := Function.uncurry f)
    (fun z => hf z.1 z.2)).mul (hU.onLeft B))

theorem split_near {U : Sq A} {f g : A → B → ℂ} {V W : Sq B} {e : ℝ}
    (hU : IsIso U) (hf : ∀ i y, ‖f i y‖ = 1) (hW : IsIso W)
    (hd : 0 ≤ d) (hfg : ∀ i y, ‖f i y - g i y‖ ≤ d) (he : 0 ≤ e)
    (hVW : Near V W e) : Near (splitOp U f V) (splitOp U g W) (e+d) := by
  have hD : Near (diagonal (Function.uncurry f)) (diagonal (Function.uncurry g)) d :=
    diagonal_near hd fun z => hfg z.1 z.2
  have hlu := hU.onLeft B
  have hD' := diagonal_iso (f := Function.uncurry f) (fun z => hf z.1 z.2)
  have hh : Near (diagonal (Function.uncurry f) * onLeft U B)
      (diagonal (Function.uncurry g) * onLeft U B) d := by
    intro x
    rw [← Matrix.sub_mul, ← mulVec_mulVec]
    simpa only [hlu x] using hD (onLeft U B *ᵥ x)
  exact (hVW.onRight he A).mul hh (hW.onRight A) (hD'.mul hlu)

end
end LinearQFT
