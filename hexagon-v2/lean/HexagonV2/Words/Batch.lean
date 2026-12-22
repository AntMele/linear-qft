import HexagonV2.Physical.Approx
import HexagonV2.PassCost.Family
import HexagonV2.Simulation.Tensor

/-!
# Simultaneous implementation of one circuit per word

A whole tensor product can have a small error even when the proof of
accuracy uses cancellation among the words. We always track that total
error. The natural scales are Kq gates and q layers for K words.
-/

noncomputable section
namespace HexagonV2.Words
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Simulation HexagonV2.Twice HexagonV2.Checks
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype W] [DecidableEq W] [Reg W]
  {I : Type} [Fintype I] [DecidableEq I] {F G : Sq A}
  {q k K l u g s p a b d : ℕ} {η ε : ℝ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


def many (I : Type) [Fintype I] (F : Sq A) := parallel (fun _ : I => F)

def Batch (I : Type) [Fintype I] [DecidableEq I] (q : ℕ) (F : Sq A) (k : ℕ) (η : ℝ) :=
  Approx (many I F) (k*(Fintype.card I*q)) (k*q) η

namespace Batch

theorem direct (I : Type) [Fintype I] [DecidableEq I] (hF : IsIso F)
    (h : Builds F (k*q) (k*q)) : Batch I q F k 0 := by
  unfold Batch
  rw [mul_left_comm k]
  exact Approx.of_builds (h.copies I) (parallel_iso fun _ => hF)

theorem mono (hf : Batch I q F k η) (hk : k ≤ l) (he : η ≤ ε) : Batch I q F l ε :=
  Approx.mono hf (Nat.mul_le_mul_right _ hk) (Nat.mul_le_mul_right _ hk) he

theorem seq (hf : Batch I q F k η) (hg : Batch I q G l ε) :
    Batch I q (G * F) (k+l) (η+ε) := by
  have hh := Approx.seq hf hg
  simp only [Batch,many,parallel_mul,add_mul] at hh ⊢
  exact hh

theorem adjoint (hf : Batch I q F k η) : Batch I q Fᴴ (7*k) η := by
  have hh := Approx.adjoint hf
  simp only [Batch,many,parallel_adjoint,mul_assoc] at hh ⊢
  exact hh

theorem view {e : B ≃ A} (hf : Batch I q F k η) (he : Wiring e) :
    Batch I q (F.submatrix e e) k η := by
  let r := Equiv.arrowCongr (Equiv.refl I) e
  have hw : Wiring r := by
    rintro ⟨i,j⟩
    obtain ⟨k,hk⟩ := he j
    exact ⟨(i,k),fun x => hk (x i)⟩
  exact Approx.change hf hw

theorem reorder {e : B ≃ A} (hf : Batch I q F k η) (he : Wiring e) :
    Batch I q (Twice.reorder e F) k η := by
  convert hf.view he using 1
  ext i j
  exact reorder_entry _ _ _ _

theorem left (hf : Batch I q F k η) (B : Type) [Fintype B] [DecidableEq B] [Reg B] :
    Batch I q (onLeft F B) k η := by
  have hh := (Approx.left hf (I → B)).change (split_layout I A B)
  unfold Batch
  convert hh using 1
  ext x y
  have hentry (v w : A × B) : onLeft F B v w =
      if v.2 = w.2 then F v.1 w.1 else 0 := by
    rcases v with ⟨_,_⟩
    rcases w with ⟨_,_⟩
    simp [onLeft_apply]
  simp [many,parallel,Matrix.submatrix_apply,hentry,onLeft_apply,splitRows,
    Fintype.prod_ite_zero,funext_iff]

theorem right (hf : Batch I q F k η) (B : Type) [Fintype B] [DecidableEq B] [Reg B] :
    Batch I q (onRight B F) k η := by
  have hh := (Approx.right hf (I → B)).change (split_layout I B A)
  unfold Batch
  convert hh using 1
  ext x y
  have hentry (v w : B × A) : onRight B F v w =
      if v.1 = w.1 then F v.2 w.2 else 0 := by
    rcases v with ⟨_,_⟩
    rcases w with ⟨_,_⟩
    simp [onRight_apply]
  simp [many,parallel,Matrix.submatrix_apply,hentry,onRight_apply,splitRows,
    Fintype.prod_ite_zero,funext_iff]

theorem tensor {V : Sq B} (hf : Batch I q F k η) (hv : Batch I q V l ε) :
    Batch I q (F ⊗ₖ V) (k+l) (η+ε) := by
  rw [← tensor_mul]
  exact (hf.left B).seq (hv.right A)

end Batch

end HexagonV2.Words
