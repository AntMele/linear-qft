import LinearQFT.Fourier.Bits
import LinearQFT.Quantum.Registers

/-!
Appendix A, one step of the exact factorization. The high input register
becomes the low output register. No bits are reversed inside a block.
-/

noncomputable section
namespace LinearQFT

theorem turn_nat (m : ℕ) : turn (m:ℝ) = 1 := by
  have hh : (m : Word 0) = 0 := by
    apply ZMod.val_injective _
    simp [ZMod.val_natCast, Nat.mod_one]
  simpa only [hh, χ_zero, pow_zero, div_one] using (χ_nat 0 m).symm

def castWord {a b : ℕ} (e : a = b) : Word a ≃ Word b :=
  Equiv.cast (congrArg Word e)

@[simp] theorem castWord_val {a b : ℕ} (e : a = b) (x : Word a) :
    (castWord e x).val = x.val := by subst b; rfl

namespace Blocks
open Matrix
open scoped Real

variable {a q : ℕ}

/-- Write the second register above the first. -/
def packOut (a q : ℕ) : Word a × Word q ≃ Word (a+q) :=
  (Equiv.prodComm _ _).trans ((joinEquiv q a).trans (castWord (Nat.add_comm q a)))

@[simp] theorem out_val (j : Word a) (k : Word q) :
    (packOut a q (j,k)).val = k.val * 2^a + j.val := by simp [packOut]

def full (j : Word a) (y : Word q) : ℂ :=
  turn ((j.val : ℝ) * y.val / 2^(a+q))

@[simp] theorem norm_full (j : Word a) (y : Word q) : ‖full j y‖ = 1 :=
  norm_turn _

/-- Apply the split operator in the two layouts. -/
def step (U : Sq (Word a)) (f : Word a → Word q → ℂ) (V : Sq (Word q)) :
    Sq (Word (a+q)) :=
  (splitOp U f V).submatrix (packOut a q).symm (joinEquiv a q).symm

theorem step_apply (U : Sq (Word a)) (f : Word a → Word q → ℂ) (V : Sq (Word q))
    (j u : Word a) (k y : Word q) :
    step U f V (packOut a q (j,k)) (joinEquiv a q (u,y)) =
      V k y * (f j y * U j u) := by
  rw [step, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, splitOp_apply]

theorem step_iso {U : Sq (Word a)} {f : Word a → Word q → ℂ} {V : Sq (Word q)}
    (hU : IsIso U) (hf : ∀ j y, ‖f j y‖ = 1) (hV : IsIso V) :
    IsIso (step U f V) :=
  (split_iso hU hf hV).coords _ _

theorem step_near {U : Sq (Word a)} {f g : Word a → Word q → ℂ}
    {V W : Sq (Word q)} {e d : ℝ}
    (hU : IsIso U) (hf : ∀ i y, ‖f i y‖ = 1) (hW : IsIso W)
    (hd : 0 ≤ d) (hfg : ∀ i y, ‖f i y - g i y‖ ≤ d) (he : 0 ≤ e)
    (hVW : Near V W e) : Near (step U f V) (step U g W) (e+d) :=
  (split_near hU hf hW hd hfg he hVW).coords _ _

theorem exact_step (a q : ℕ) :
    qft (a+q) = step (qft a) full (qft q) := by
  ext i l
  obtain ⟨⟨j,k⟩,rfl⟩ := (packOut a q).surjective i
  obtain ⟨⟨u,y⟩,rfl⟩ := (joinEquiv a q).surjective l
  rw [step_apply, qft_formula, qft_formula, qft_formula, join_apply, join_val,
    out_val, sc_add, full]
  push_cast
  have h :
      ((u.val : ℝ)*2^q + y.val) * (k.val*2^a + j.val) / 2^(a+q) =
        ↑(u.val*k.val : ℕ) + ((y.val:ℝ)*k.val/2^q +
          ((j.val:ℝ)*y.val/2^(a+q) + (u.val:ℝ)*j.val/2^a)) := by
    push_cast
    rw [pow_add]
    field_simp
    ring
  rw [h, turn_add, turn_nat, turn_add, turn_add]
  ring

end Blocks
end LinearQFT
