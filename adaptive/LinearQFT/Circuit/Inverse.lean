import LinearQFT.Circuit.Gates

/-! Running a coherent circuit backwards, including the work registers. -/

noncomputable section
namespace LinearQFT.Circuit
open Matrix

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [Fintype A] [Fintype B] in
theorem adjoint_perm (e : A ≃ B) : (perm e)ᴴ = perm e.symm := by
  ext i j
  simp [conjTranspose_apply, perm, Equiv.eq_symm_apply, eq_comm,
    apply_ite (starRingEnd ℂ)]

theorem adjoint_hadamard : hadamardᴴ = hadamard := by
  ext i j
  cases i <;> cases j <;> simp [hadamard, conjTranspose_apply]

theorem adjoint_rotation {p : ℕ} (t : Word p) : (rotation t)ᴴ = rotation (-t) := by
  ext i j
  cases i <;> cases j <;> simp [rotation, conjTranspose_apply, χ_neg]

omit [Fintype A] [Fintype B] [DecidableEq A] in
theorem adjoint_left (U : Sq A) : (onLeft U B)ᴴ = onLeft Uᴴ B := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases he : x = y
  · subst y; simp [conjTranspose_apply, onLeft_apply]
  · simp [conjTranspose_apply, onLeft_apply, he, Ne.symm he]

variable [Reg A] [Reg B] {P g a : ℕ} {U : Sq A}

omit [Reg A] in
theorem restored_adjoint {V : Sq (A × B)} (hv : IsIso V)
    (h : V * zeroIn A B = zeroIn A B * U) :
    Vᴴ * zeroIn A B = zeroIn A B * Uᴴ := by
  have he : U * Uᴴ = 1 := Matrix.mul_eq_one_comm.mp (restored_iso hv h).gram
  calc
    _ = Vᴴ * (zeroIn A B * (U * Uᴴ)) := by rw [he, Matrix.mul_one]
    _ = _ := by
      rw [← Matrix.mul_assoc (zeroIn _ _), ← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hv.gram, Matrix.one_mul]

theorem Gates.adjoint (h : Gates P U g a) : Gates P Uᴴ g a := by
  induction h with
  | skip => rw [conjTranspose_one]; exact .skip
  | H => rw [adjoint_hadamard]; exact .H
  | X => rw [adjoint_perm]; exact .X
  | phase t ht => rw [adjoint_rotation]; exact .phase _ ht
  | cnot => rw [adjoint_perm]; exact .cnot
  | mul _ _ ih ih' =>
    rw [conjTranspose_mul, Nat.add_comm, max_comm]
    exact ih'.mul ih
  | left _ _ ih => rw [adjoint_left]; exact ih.left _
  | view _ he ih => exact ih.view he
  | clean hv he ih => exact ih.clean (restored_adjoint hv.iso he)
  | mono _ hg ha ih => exact ih.mono hg ha

end LinearQFT.Circuit
