import UnitaryQFT.Precision.Small
import UnitaryQFT.Precision.Tests

/-! # The width threshold

The smallest width at which the error cannot be zero is four. -/

noncomputable section
namespace UnitaryQFT
open LinearQFT LinearQFT.Circuit LinearQFT.Compiler

variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  {n g : ℕ} {V : Sq A}

theorem Precision.Tests.positive (T : Precision.Tests n V) {W : Sq (A × B)}
    (z : B) (h : Discrete W g) :
    0 < Process.diamond (reduced W z) (Process.single V) := by
  by_contra! hd
  have hc := (T.diamond_raw h (by norm_num : (0:ℝ) < 1) hd).2
  rw [mul_zero] at hc
  exact (not_le_of_gt (by positivity)) hc

/-- An exact data channel, with arbitrary discarded work registers. -/
def ExactChannel (V : Sq A) : Prop :=
  ∃ (B : Type) (_ : Reg B) (_ : Fintype B) (_ : DecidableEq B) (z : B) (U : Sq (A × B))
    (g : ℕ), Discrete U g ∧ Process.diamond (reduced U z) (Process.single V) = 0

theorem exact_of_discrete (h : Discrete V g) : ExactChannel V := by
  let z : Word 1 := 0
  have hu := h.left (Word 1)
  have he : onLeft V (Word 1) * init A z = init A z * V := by
    ext ⟨i,r⟩ j
    rw [mul_init,init_mul,onLeft_apply]
  refine ⟨Word 1,inferInstance,inferInstance,inferInstance,z,_,g,hu,le_antisymm ?_ ?_⟩
  · have hh := joint_diamond hu.iso h.iso le_rfl (show
      Near (onLeft V (Word 1) * init A z) (init A z * V) 0 by rw [he]; exact near_self _)
    simpa using hh
  · have ht : (reduced (onLeft V (Word 1)) z).TP :=
      (Process.TP.single (hu.iso.mul (init_iso z))).seq readRight_tp
    have hh := ((Process.diamond_le ht (Process.TP.single h.iso) _).mp le_rfl).noRef
      (TraceLE.zero.mono (by norm_num : (0:ℝ) ≤ 1))
    exact (norm_nonneg _).trans (hh _ iso_one.op)

theorem exact_qft_iff (n : ℕ) : ExactChannel (qft n) ↔ n ≤ 3 := by
  constructor
  · rintro ⟨B,hB,hF,hD,z,U,g,h,he⟩
    by_contra! hl
    exact (Precision.ordinary hl).positive z h |>.ne he.symm
  · intro hn
    obtain ⟨_,_,h,_⟩ := Precision.small_exact hn
    exact exact_of_discrete h.discrete

theorem exact_controlled_iff (n : ℕ) : ExactChannel (ctrl (qft n)) ↔ n ≤ 3 := by
  constructor
  · rintro ⟨B,hB,hF,hD,z,U,g,h,he⟩
    by_contra! hl
    exact (Precision.controlled hl).positive z h |>.ne he.symm
  · intro hn
    obtain ⟨_,_,_,h⟩ := Precision.small_exact hn
    exact exact_of_discrete h.discrete

end UnitaryQFT
