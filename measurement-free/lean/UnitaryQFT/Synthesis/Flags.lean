import UnitaryQFT.Synthesis.Block

/-!
A Boolean circuit supplies three output bits. The first rejects an input
and the other two select a fourth root of unity. Copying the rejection
bit to a fresh qubit before running the circuit in reverse realizes the
zero entries in the block, without a measurement.
-/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit LinearQFT.Compiler

def flagValue (b : Bool × Bool × Bool) : ℂ :=
  if b.1 then 0 else (if b.2.1 then -1 else 1)*(if b.2.2 then Complex.I else 1)

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {f : A → ℂ} {g : ℕ}

def FlagCircuit (f : A → ℂ) (g : ℕ) : Prop :=
  ∃ e : Equiv.Perm (A × (Bool × Bool × Bool)), Reversible 3 e g g ∧
    ∀ x, flagValue (e (x, (false,false,false))).2 = f x

namespace FlagCircuit

private theorem reject :
    Compiles (Matrix.diagonal (fun b : Bool => if b then (0:ℂ) else 1)) 1 := by
  apply Compiles.of_aux (Reversible.cnot (P := 3)).gate (by simp [width_bool]) le_rfl
    (by decide)
  intro x y
  cases x <;> cases y <;> simp [move,zeros_bool]

private theorem flag_diagonal : Compiles (Matrix.diagonal flagValue) 3 := by
  have hp := (((Phase.single (1 : Word 1) (by decide : 1 ≤ 3)).left Bool).mul
    ((Phase.single (1 : Word 2) (by decide : 2 ≤ 3)).right Bool)).right Bool
  rw [minus_one,Sign.quarter] at hp
  have h := (reject.left (Bool × Bool)).mul (Compiles.of_gate hp.gate)
  convert h using 1
  ext ⟨x,u⟩ ⟨y,v⟩
  rw [Matrix.mul_diagonal,onLeft_apply]
  by_cases hv : u = v
  · subst v
    cases x <;> cases y <;> simp [flagValue]
  · simp [hv]

/-- The gate count includes evaluation and reversal of the encoder,
the rejection CNOT and two single-qubit phase gates. -/
theorem diagonal_cost (h : FlagCircuit f g) : Compiles (Matrix.diagonal f) (2*g+6) := by
  obtain ⟨e,he,hf⟩ := h
  have hi : Reversible 3 e.symm g g := he.inverse (fun z => e.symm_apply_apply z)
  have hc : Compiles (Matrix.diagonal (fun z : A × (Bool × Bool × Bool) => flagValue z.2)) 3 := by
    have hu := (flag_diagonal.left A).view (Wiring.comm _ _)
    convert hu using 1
    ext ⟨x,u⟩ ⟨y,v⟩
    change Matrix.diagonal _ (x,u) (y,v) = onLeft (Matrix.diagonal flagValue) A (u,x) (v,y)
    by_cases hxy : x = y <;> simp [onLeft_apply,hxy,Matrix.diagonal_apply]
  have hw := ((Compiles.of_gate hi.gate).mul (hc.mul (Compiles.of_gate he.gate))).hide
  have heq : zeroBlock (init A (zeros (Bool × Bool × Bool)))
      (move e.symm * (Matrix.diagonal (fun z => flagValue z.2) * move e)) =
      Matrix.diagonal f := by
    ext x y
    rw [read_block,move_perm e.symm,LinearQFT.perm_mul,move_col,Equiv.symm_symm]
    simp [Matrix.diagonal_apply,zeros_prod,zeros_bool,hf]
  rw [heq] at hw
  exact hw.mono (by simp only [width_prod,width_bool]; omega)

theorem diagonal (h : FlagCircuit f g) : Compiles (Matrix.diagonal f) (2*g+20) :=
  h.diagonal_cost.mono (by omega)

end FlagCircuit
end UnitaryQFT
