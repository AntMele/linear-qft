import LinearQFT.Compiler.Basis

/-! Track scratch space in the expansion from eighth-turn phases to
H, T and CNOT. The gate rules follow LinearQFT.Compiler.Discrete, with
an additional index for the maximum simultaneously live clean ancillas. -/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit LinearQFT.Compiler

inductive Alphabet :
    {A : Type} → [Reg A] → [Fintype A] → [DecidableEq A] → Sq A → ℕ → ℕ → Prop
  | skip {A : Type} [Reg A] [Fintype A] [DecidableEq A] : Alphabet (1 : Sq A) 0 0
  | had : Alphabet hadamard 1 0
  | piOverFour : Alphabet T 1 0
  | cnot : Alphabet (perm cx) 1 0
  | mul {A : Type} [Reg A] [Fintype A] [DecidableEq A] {U V : Sq A} {g k a b : ℕ}
      (hv : Alphabet V k b) (hu : Alphabet U g a) : Alphabet (V * U) (k+g) (max b a)
  | left {A : Type} [Reg A] [Fintype A] [DecidableEq A] {U : Sq A} {g a : ℕ}
      (hu : Alphabet U g a) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
      Alphabet (onLeft U B) g a
  | view {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {U : Sq A} {g a : ℕ} (hu : Alphabet U g a) {e : B ≃ A} (he : Wiring e) :
      Alphabet (U.submatrix e e) g a
  | clean {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {U : Sq A} {V : Sq (A × B)} {g a : ℕ} (hv : Alphabet V g a)
      (restored : V * zeroIn A B = zeroIn A B * U) : Alphabet U (g + width B) (a + width B)
  | mono {A : Type} [Reg A] [Fintype A] [DecidableEq A] {U : Sq A} {g k a b : ℕ}
      (hu : Alphabet U g a) (hg : g ≤ k) (ha : a ≤ b) : Alphabet U k b

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {g a : ℕ} {U : Sq A}


theorem Alphabet.discrete (h : Alphabet U g a) : Discrete U g := by
  induction h with
  | skip => exact .skip
  | had => exact .had
  | piOverFour => exact .piOverFour
  | cnot => exact .cnot
  | mul _ _ ih ih' => exact .mul ih ih'
  | left _ _ ih => exact ih.left _
  | view _ he ih => exact ih.view he
  | clean _ he ih => exact ih.clean he
  | mono _ hg _ ih => exact ih.mono hg

namespace Alphabet

theorem rot_count (n : ℕ) : Alphabet (rotation (n : Word 3)) n 0 := by
  induction n with
  | zero =>
    have he : rotation (0 : Word 3) = 1 := by ext i j; simp [rotation,diagonal_apply,one_apply]
    rw [Nat.cast_zero,he]
    exact .skip
  | succ n ih =>
    rw [Nat.cast_succ,rot_add]
    exact .mul ih .piOverFour

theorem small_rotation {p : ℕ} (t : Word p) (h : p ≤ 3) : Alphabet (rotation t) 7 0 := by
  let z := scaled 3 p t.val
  have he : rotation (z.val : Word 3) = rotation t := by
    have hc : χ z = χ t := by simpa only [ZMod.natCast_zmod_val] using χ_scaled h t.val
    simp only [rotation,ZMod.natCast_zmod_val,hc]
  rw [← he]
  exact (rot_count z.val).mono (Nat.le_of_lt_succ (ZMod.val_lt z)) le_rfl

theorem bit_flip : Alphabet (perm flipBit) 9 0 := by
  have he : perm flipBit = hadamard * rotation (1 : Word 1) * hadamard := by
    ext i j
    cases i <;> cases j <;>
      norm_num [perm,flipBit,Matrix.mul_apply,rotation,hadamard,minus_one,sc_mul]
  rw [he]
  exact .mul (.mul .had (small_rotation _ (by decide))) .had

theorem of_gates (h : Gates 3 U g a) : Alphabet U (9*g) a := by
  induction h with
  | skip => exact .skip
  | H => exact .mono .had (by decide) le_rfl
  | X => exact bit_flip
  | phase t hp => exact (small_rotation t hp).mono (by decide) le_rfl
  | cnot => exact .mono .cnot (by decide) le_rfl
  | mul _ _ hv hu => rw [mul_add]; exact .mul hv hu
  | left _ _ ih => exact ih.left _
  | view _ h ih => exact ih.view h
  | clean _ h ih => exact (ih.clean h).mono (by omega) le_rfl
  | mono _ h ha ih => exact ih.mono (by omega) ha

end Alphabet
end UnitaryQFT
