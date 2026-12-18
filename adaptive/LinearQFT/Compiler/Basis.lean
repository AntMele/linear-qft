import LinearQFT.Circuit.Controlled

/-!
The target alphabet is H, T and CNOT. The T gate has the positive
phase exp(πi/4). A reset of a clean ancillary register is also charged.
-/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix

def T := rotation (1 : Word 3)

inductive Discrete :
    {A : Type} → [Reg A] → [Fintype A] → [DecidableEq A] → Sq A → ℕ → Prop
  | skip {A : Type} [Reg A] [Fintype A] [DecidableEq A] : Discrete (1 : Sq A) 0
  | had : Discrete hadamard 1
  | piOverFour : Discrete T 1
  | cnot : Discrete (perm cx) 1
  | mul {A : Type} [Reg A] [Fintype A] [DecidableEq A] {U V : Sq A} {g k : ℕ}
      (hv : Discrete V k) (hu : Discrete U g) : Discrete (V * U) (k+g)
  | left {A : Type} [Reg A] [Fintype A] [DecidableEq A] {U : Sq A} {g : ℕ}
      (hu : Discrete U g) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
      Discrete (onLeft U B) g
  | view {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {U : Sq A} {g : ℕ} (hu : Discrete U g) {e : B ≃ A} (he : Wiring e) :
      Discrete (U.submatrix e e) g
  | clean {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {U : Sq A} {V : Sq (A × B)} {g : ℕ} (hv : Discrete V g)
      (restored : V * zeroIn A B = zeroIn A B * U) : Discrete U (g + width B)
  | mono {A : Type} [Reg A] [Fintype A] [DecidableEq A] {U : Sq A} {g k : ℕ}
      (hu : Discrete U g) (hg : g ≤ k) : Discrete U k

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {g a : ℕ} {U : Sq A}

theorem Discrete.iso (h : Discrete U g) : IsIso U := by
  induction h with
  | skip => exact iso_one
  | had => exact hadamard_iso
  | piOverFour => exact (Gates.phase (1 : Word 3) le_rfl).iso
  | cnot => exact perm_iso _
  | mul _ _ ih ih' => exact ih.mul ih'
  | left _ _ ih => exact ih.onLeft _
  | view _ _ ih => exact ih.coords _ _
  | clean _ he ih => exact restored_iso ih he
  | mono _ _ ih => exact ih

theorem rot_add {p : ℕ} (x y : Word p) :
    rotation (x+y) = rotation x * rotation y := by
  rw [rotation,rotation,rotation,diagonal_mul_diagonal]
  congr 1
  funext b
  cases b <;> simp [χ_add]

theorem rot_count (n : ℕ) : Discrete (rotation (n : Word 3)) n := by
  induction n with
  | zero =>
    have he : rotation (0 : Word 3) = 1 := by ext i j; simp [rotation,diagonal_apply,one_apply]
    rw [Nat.cast_zero,he]
    exact .skip
  | succ n ih =>
    rw [Nat.cast_succ,rot_add]
    exact .mul ih .piOverFour

theorem small_rotation {p : ℕ} (t : Word p) (h : p ≤ 3) : Discrete (rotation t) 7 := by
  let z := scaled 3 p t.val
  have he : rotation (z.val : Word 3) = rotation t := by
    have hc : χ z = χ t := by simpa only [ZMod.natCast_zmod_val] using χ_scaled h t.val
    simp only [rotation,ZMod.natCast_zmod_val,hc]
  rw [← he]
  exact (rot_count z.val).mono (Nat.le_of_lt_succ (ZMod.val_lt z))

theorem bit_flip : Discrete (perm flipBit) 9 := by
  have he : perm flipBit = hadamard * rotation (1 : Word 1) * hadamard := by
    ext i j
    cases i <;> cases j <;>
      norm_num [perm,flipBit,Matrix.mul_apply,rotation,hadamard,minus_one,sc_mul]
  rw [he]
  exact .mul (.mul .had (small_rotation _ (by decide))) .had

theorem of_gates (h : Gates 3 U g a) : Discrete U (9*g) := by
  induction h with
  | skip => exact .skip
  | H => exact .mono .had (by decide)
  | X => exact bit_flip
  | phase t hp => exact (small_rotation t hp).mono (by decide)
  | cnot => exact .mono .cnot (by decide)
  | mul _ _ hv hu => rw [mul_add]; exact .mul hv hu
  | left _ _ ih => exact ih.left _
  | view _ h ih => exact ih.view h
  | clean _ h ih => exact (ih.clean h).mono (by omega)
  | mono _ h _ ih => exact ih.mono (by omega)

end LinearQFT.Compiler
