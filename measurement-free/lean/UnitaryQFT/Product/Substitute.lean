import UnitaryQFT.Product.Overload

/-! Turning a recursive check into the matrices and input arrays
required by the cyclic circuit. A renumbering flattens the nested
disjoint unions without changing the action on the retained labels. -/
noncomputable section
namespace UnitaryQFT.Product.Check
open Matrix Finset

variable {M : ℕ} {I K J : Type} [Fintype I] [DecidableEq K]
  (f : Check M I K J) {i j : ℕ} (e : Fin i ≃ I) (d : Fin j ≃ J)

def renumber : Check M (Fin i) K (Fin j) where
  U := f.U.submatrix id e
  V := f.V.submatrix id e
  A := f.A.submatrix d e
  B := f.B.submatrix d e
  uv := by rw [transpose_submatrix,submatrix_mul_equiv,f.uv,submatrix_id_id]
  ab := by rw [transpose_submatrix,submatrix_mul_equiv,f.ab]; rfl
  av := by rw [transpose_submatrix,submatrix_mul_equiv,f.av]; rfl
  bu := by rw [transpose_submatrix,submatrix_mul_equiv,f.bu]; rfl

theorem renumber_kills {w : Grid M I → Grid M I → ℕ} {b : ℕ} (h : f.kills w b) :
    (f.renumber e d).kills (fun u v => w (u ∘ e.symm) (v ∘ e.symm)) b := by
  intro u v hw hg
  simp only [renumber,good,submatrix_mulVec_equiv,Function.comp_id] at hg ⊢
  apply h _ _ hw
  ext j
  simpa only [Pi.add_apply,Pi.zero_apply,Function.comp_apply,Equiv.apply_symm_apply]
    using congrFun hg (d.symm j)

variable [Fintype K] [Fintype J] [NeZero M]

theorem axes {w : Grid M I → Grid M I → ℕ} {b : ℕ} {S T : Finset (Grid M I)}
    (h : f.kills w b) (hs : ∀ u ∈ S, ∀ v ∈ T, w u v ≤ b) (x y : Grid M K) :
    (f.Aᵀ)ᵀ * f.Bᵀ = 0 ∧
    (f.Bᵀ)ᵀ *ᵥ (f.Uᵀ *ᵥ x) = 0 ∧
    (f.Aᵀ)ᵀ *ᵥ (f.Vᵀ *ᵥ y) = 0 ∧
    screens f.Aᵀ f.Bᵀ S T (f.Uᵀ *ᵥ x) (f.Vᵀ *ᵥ y) ∧
    wave (f.Uᵀ *ᵥ x) (f.Vᵀ *ᵥ y) = wave x y := by
  refine ⟨?_,?_,?_,f.screen (fun u hu v hv => h u v (hs u hu v hv)) x y,f.product x y⟩
  · rw [transpose_transpose,f.ab]
  · rw [transpose_transpose,mulVec_mulVec,f.bu,zero_mulVec]
  · rw [transpose_transpose,mulVec_mulVec,f.av,zero_mulVec]

end UnitaryQFT.Product.Check
