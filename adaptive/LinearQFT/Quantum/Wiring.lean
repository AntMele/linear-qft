import LinearQFT.Quantum.Attach

/-!
Grouping registers and discarding unused ones. The formulas on product
matrices do not require positivity or normalization of the data matrix.
-/

noncomputable section
namespace LinearQFT
open Matrix Finset

variable {A B C D : Type}

section
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [DecidableEq A] [Fintype B] in
theorem perm_conj (e : A ≃ B) (X : Sq A) (u v : B) :
    (perm e * X * (perm e)ᴴ) u v = X (e.symm u) (e.symm v) := by
  rw [Matrix.mul_apply]
  simp only [perm_mul, conjTranspose_apply]
  classical
  simp only [perm, of_apply, ← Equiv.symm_apply_eq]
  simp [apply_ite (starRingEnd ℂ), mul_ite]

omit [DecidableEq B] in
theorem Process.act_right (F : Process B C) (X : Sq A) (Y : Sq B) :
    (F.afterLeft A).act (tensor X Y) = tensor X (F.act Y) := by
  ext ⟨i,r⟩ ⟨j,s⟩
  simp [afterLeft, act, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    tensor_entry, onRight_apply, conjTranspose_apply, mul_ite,
    apply_ite (starRingEnd ℂ), mul_sum, sum_mul, mul_assoc, mul_comm]

theorem readRight_tensor (X : Sq A) (Y : Sq B) :
    (readRight A B).act (tensor X Y) = Y.trace • X := by
  ext i j
  change (∑ s : B, (readRight A B).K s * tensor X Y * ((readRight A B).K s)ᴴ) i j = _
  rw [Matrix.sum_apply, smul_apply, smul_eq_mul, trace, sum_mul]
  apply sum_congr rfl
  intro s _
  rw [Matrix.mul_apply]
  simp only [readRight_mul, conjTranspose_apply]
  simp [readRight, apply_ite (starRingEnd ℂ), mul_ite, tensor_entry]
  exact mul_comm _ _

omit [DecidableEq B] in
theorem pure_trace (y : Ket B) : (pureState y).trace = (↑(len y^2) : ℂ) := by
  simp [trace, pureState, vecMulVec_apply, len_sq, Complex.mul_conj, Complex.sq_norm]

theorem discard_right (X : Sq A) {y : Ket B} (h : len y = 1) :
    (readRight A B).act (tensor X (pureState y)) = X := by
  simp [readRight_tensor, pure_trace, h]

omit [DecidableEq A] [DecidableEq B] in
theorem Process.DiamondLE.change {F G F' G' : Process A B} {d : ℝ}
    (h : DiamondLE F G d) (hf : ∀ X, F'.act X = F.act X) (hg : ∀ X, G.act X = G'.act X) :
    DiamondLE F' G' d := by
  intro R _ _ X hx
  rw [ext_ref hf, ← ext_ref hg]
  exact h R _ hx

variable [Fintype C] [DecidableEq C]

theorem unassoc_tensor (X : Sq A) (Y : Sq B) (Z : Sq C) :
    (Process.single (perm (Equiv.prodAssoc A B C).symm)).act (tensor X (tensor Y Z)) =
      tensor (tensor X Y) Z := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨i,j⟩,k⟩
  rw [Process.single_act, perm_conj]
  exact (mul_assoc (X a i) (Y b j) (Z c k)).symm

theorem assoc_tensor (X : Sq A) (Y : Sq B) (Z : Sq C) :
    (Process.single (perm (Equiv.prodAssoc A B C))).act (tensor (tensor X Y) Z) =
      tensor X (tensor Y Z) := by
  ext ⟨a,b,c⟩ ⟨i,j,k⟩
  rw [Process.single_act, perm_conj]
  exact mul_assoc (X a i) (Y b j) (Z c k)

end

end LinearQFT
