import UnitaryQFT.Retain.Wires

/-! The comparison block need only be a contraction. We use the input phase to bound errors before it and the output phase to bound errors after it. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Retain

open Twirl Layer Outer Calibration Words Shifts
variable {A B : Type} {q p a b n m k r g j : ℕ} {d e : ℝ}


theorem follow [Reg A] [Fintype A] [DecidableEq A] {X Y : Sq A}
    {a b : Circuit A} (ha : Close a X d) (hb : Close b Y e) (hY : ‖Y‖ ≤ 1) :
    Close (seq a b) (Y*X) (d+e) := by
  obtain ⟨M,hm,h₁⟩ := ha
  obtain ⟨N,hn,h₂⟩ := hb
  refine ⟨_,hm.seq hn,?_⟩
  rw [show N*M-Y*X = Y*(M-X)+(N-Y)*M by rw [sub_mul,mul_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hY).trans h₁))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (contract hm)).trans h₂)))

variable {c : Circuit (Word n)} {X : Sq (Word n)} {v : Circuit (Shift n)} {Φ : Angle n}

def front (v : Circuit (Shift n)) :=
  view (left v (Unit × Word n)) (before n Unit)

def back (v : Circuit (Shift n)) :=
  view (left (adj v) (Unit × Word n)) (after n Unit)

theorem front_ok (h : Close v (phasePair Φ) d) :
    Close (front v) (inputPhase Φ Unit) d := by
  rw [inputPhase_eq]
  exact (h.left _).view _ _ (by rintro x ((i|i)|(i|i)) <;> rfl)

theorem back_ok (h : Close v (phasePair Φ) d) :
    Close (back v) (outputPhase Φ Unit) d := by
  rw [outputPhase_eq]
  exact (h.adj.left _).view _ _ (by rintro x ((i|i)|(i|i)) <;> rfl)

def translated (c : Circuit (Word n)) (v : Circuit (Shift n)) : Circuit (Space n Unit) :=
  seq (front v) (seq (seq (seq (fromInput n Unit)
    (left (left c Unit) (Shift n))) (back v)) (toOutput n Unit))

theorem translated_size (hc : Size c g) (hv : Size v j) :
    Size (translated c v) (g+8*j+156*n+2) := by
  obtain ⟨ha,hb⟩ := shifts_size n Unit
  exact (((hv.left _).view _).seq (((ha.seq ((hc.left _).left _)).seq
    ((hv.adj.left _).view _)).seq hb)).mono (by omega)

theorem translated_ok (hc : Close c X d) (hv : Close v (phasePair Φ) e) :
    Close (translated c v) (multiplex (Taylor.sandwich Φ (onLeft X Unit))) (d+2*e) := by
  obtain ⟨ha,hb⟩ := shifts_has n Unit
  have hx := (Layer.exact ha).seq ((hc.left Unit).left _) (contract ha)
  have hy := follow hx (back_ok hv) (iso_op_le (diagonal_iso fun _ => norm_turn _))
  have hz := (front_ok hv).seq (Banks.finish_exact hy hb)
    (iso_op_le (diagonal_iso fun _ => norm_turn _))
  rw [sandwich_eq]
  simp only [Matrix.mul_assoc,zero_add] at hz ⊢
  exact hz.mono (by linarith)

end Retain

end UnitaryQFT.Preprocessing.Wired
