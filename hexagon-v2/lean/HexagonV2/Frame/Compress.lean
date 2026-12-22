import HexagonV2.Frame.Project
import HexagonV2.Physical.Close

/-!
# Compressing the offsets

We reverse the small transforms on the offsets, undo their preparation
and include their wires in the zero block.
-/

noncomputable section
namespace HexagonV2.Frame
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t : ℕ} {η ε : ℝ}
open HexagonV2.Arrange HexagonV2.Simulation HexagonV2.Correction HexagonV2.Twice


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


theorem compressed {T U : Sq (In q g)} (hu : U * init (Wide q (g+1)) (zeros (Row q g)) =
    Overlap.attach g (window (2^q) (2^r))) :
    zeroBlock (init (Wide q (g+1)) (zeros (Row q g)))
      (Uᴴ * ((forward (2^q) g)ᴴ * (T * U))) = compress (2^r) T := by
  rw [Correction.compress,← forward_offsets,← hu,zeroBlock]
  simp only [conjTranspose_mul,Matrix.mul_assoc]

theorem remove_offsets {T : Sq (In q g)} (hr : r ≤ q)
    (ht : Close T a b η) (hf : Close (forward (2^q) g) c d ε) :
    Close (compress (2^r) T)
      (g*(r*9)+a+7*c+7*(g*(r*9))+g*q) (9+b+7*d+63) (η+ε) := by
  obtain ⟨U,hu,_,he⟩ := window_bank g hr
  have hh := (((hu.close.seq ht).seq hf.adjoint).seq hu.adjoint.close).restrict
  rw [compressed he,zero_add,add_zero] at hh
  simpa only [Row,width_array,Fintype.card_fin,width_word] using hh

theorem offset_layer :
    ∃ c : ℕ, ∀ q g r : ℕ, 8 ≤ q → 0 < g → g+1 ≤ 2^q → r ≤ 3*q*g →
      Close (forward (2^q) g) (c*(q*(g+1))) (c*q) (1/2^r) := by
  obtain ⟨a,ha⟩ := HexagonV2.Words.short_batches
  refine ⟨2*a,?_⟩
  intro q g r hq hg hm hr
  haveI : Nonempty (Fin g) := ⟨⟨0,hg⟩⟩
  have hh := ha (Fin g) q q r hq (by omega) (by omega)
  rw [Fintype.card_fin] at hh
  rw [Correction.forward,qubit_fourier]
  exact ((hh (by omega) hr).right (Wide q (g+1))).close.mono
    (by ring_nf; omega) (by ring_nf; omega) le_rfl

theorem restricted_layer :
    ∃ c : ℕ, ∀ q g r t : ℕ, 8 ≤ q → 0 < g → g+1 ≤ 2^q → r ≤ 3*q*g →
      Close (base q t g) (c*(q*(g+1))) (c*q) (1/2^r+1/2^r) := by
  obtain ⟨a,ha⟩ := input_test
  obtain ⟨b,hb⟩ := output_test
  obtain ⟨d,hd⟩ := overlap_layer
  refine ⟨2*(a+b+d),?_⟩
  intro q g r t hq hg hm hr
  have hh := ((ha q g (2^t)).close.seq (hd q g r hq hg hm hr).close).seq
    (hb q g (2^t)).close
  rw [← Matrix.mul_assoc,zero_add,add_zero] at hh
  have hh' : (g+1)*(q+1) ≤ 2*(q*(g+1)) := by
    rw [mul_comm (g+1),← mul_assoc]; gcongr; omega
  have ha' := Nat.mul_le_mul_left a hh'
  have hb' := Nat.mul_le_mul_left b hh'
  have haq := Nat.mul_le_mul_left a (show q+1 ≤ 2*q by omega)
  have hbq := Nat.mul_le_mul_left b (show q+1 ≤ 2*q by omega)
  exact hh.mono (by ring_nf at ha' hb' ⊢; omega) (by ring_nf at haq hbq ⊢; omega) le_rfl

end HexagonV2.Frame
