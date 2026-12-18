import LinearQFT.Compiler.Cleanup

/-! Reduction of coherent gates to dyadic rotations. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

def Rotations (S : Bank) (P k : ℕ) :=
  ∀ {p : ℕ} (a : Word p), p ≤ P → Sim S (Process.single (rotation a)) 9 k

variable {P a : ℕ} {U : Sq A}

theorem Rotations.gates (h : Rotations S P k) (hu : Gates P U g a) :
    Sim S (Process.single U) (9*g) (k*g) := by
  induction hu with
  | skip => rw [Nat.mul_zero]; exact .fixed (.coherent .skip)
  | H => exact (Sim.fixed (Runtime.coherent Discrete.had)).mono (by decide) (Nat.zero_le _)
  | X => exact (Sim.fixed (Runtime.coherent bit_flip)).mono le_rfl (Nat.zero_le _)
  | phase t hp => rw [Nat.mul_one,Nat.mul_one]; exact h t hp
  | cnot => exact (Sim.fixed (Runtime.coherent Discrete.cnot)).mono (by decide) (Nat.zero_le _)
  | mul _ _ hv hu =>
    rw [add_comm,mul_add,mul_add]
    exact hu.single_mul hv
  | left _ _ ih => exact ih.left _
  | view _ he ih => exact ih.view he he
  | clean _ he ih =>
    rw [mul_add,mul_add]
    exact (ih.clean he).mono (by omega) (by omega)
  | mono _ hg _ ih => exact ih.mono (Nat.mul_le_mul_left _ hg) (Nat.mul_le_mul_left _ hg)

end LinearQFT.Compiler
