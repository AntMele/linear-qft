import HexagonV2.Physical.Composition

/-!
# Approximation by a scheduled circuit

Each use carries its own physical implementation, a joint error bound
and a schedule. Composition adds the errors and the two resource bounds.
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

open HexagonV2.Simulation HexagonV2.Twice
variable {W : Type} [Fintype W] [DecidableEq W] [Reg W]
  {D E : Device A} {η ε : ℝ} {M : Sq (A × W)}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


def Approx (F : Sq A) (g d : ℕ) (η : ℝ) :=
  ∃ D : Device A, Realized D g d ∧ D.implements F η

namespace Approx

theorem of_builds (h : Builds U g d) (hu : IsIso U) : Approx U g d 0 :=
  ⟨_,realized_matrix (w:=zeros Unit) rfl (by simp) (h.left Unit),
    Device.ofMatrix_implements (perfect _ hu)⟩

theorem iso (h : Approx U g d η) : IsIso U := by
  obtain ⟨_,_,h⟩ := h
  exact h.ideal

theorem nonneg (h : Approx U g d η) : 0 ≤ η := by
  obtain ⟨_,_,h⟩ := h
  exact h.nonneg

theorem mono (hu : Approx U g d η) (hg : g ≤ a) (hd : d ≤ b) (he : η ≤ ε) :
    Approx U a b ε := by
  obtain ⟨D,hD,h⟩ := hu
  exact ⟨D,hD.mono hg hd,h.actual,h.ideal,h.nonneg.trans he,h.error.mono he⟩

theorem seq (hu : Approx U g d η) (hv : Approx V h t ε) :
    Approx (V * U) (g+h) (d+t) (η+ε) := by
  obtain ⟨D,hD,hU⟩ := hu
  obtain ⟨E,hE,hV⟩ := hv
  exact ⟨_,hD.seq hE,Device.seq_correct hU hV⟩

theorem adjoint (hu : Approx U g d η) : Approx Uᴴ (7*g) (7*d) η := by
  obtain ⟨D,hD,hU⟩ := hu
  exact ⟨_,hD.back,hU.back⟩

theorem change {e : B ≃ A} (hu : Approx U g d η) (he : Wiring e) :
    Approx (U.submatrix e e) g d η := by
  obtain ⟨D,hD,hU⟩ := hu
  exact ⟨_,hD.change he,hU.wire _ _⟩

theorem reorder {e : B ≃ A} (hu : Approx U g d η) (he : Wiring e) :
    Approx (Twice.reorder e U) g d η := by
  convert hu.change he using 1
  ext i j
  exact reorder_entry _ _ _ _

theorem left (hu : Approx U g d η) (B : Type) [Fintype B] [Reg B] [DecidableEq B] :
    Approx (onLeft U B) g d η := by
  obtain ⟨D,hD,hU⟩ := hu
  exact ⟨_,hD.left B,hU.left B⟩

theorem right (hu : Approx U g d η) (B : Type) [Fintype B] [Reg B] [DecidableEq B] :
    Approx (onRight B U) g d η := by
  obtain ⟨D,hD,hU⟩ := hu
  exact ⟨_,hD.right B,hU.right B⟩

end Approx

end HexagonV2.Physical
