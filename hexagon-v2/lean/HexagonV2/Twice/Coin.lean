import HexagonV2.Twice.Clean

/-!
# Preparing the phase register from binary zeros

The phase register of the amplification lemma is uniform in a finite
set. Regroup the wires and conjugate by Hadamards to recover an ordinary
circuit whose work inputs and outputs use the computational basis.
-/

noncomputable section
namespace HexagonV2.Twice
open HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

open UnitaryQFT.Shifts

def phaseLayout (A B : Type) (m : ℕ) :
    (A × B × Word m) ≃ ((A × B) × Fin (2^m)) :=
  (Equiv.prodAssoc A B (Word m)).symm.trans
    ((Equiv.refl _).prodCongr (ZMod.finEquiv (2^m)).toEquiv.symm)

def loadCoin (A B : Type) [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] (m : ℕ) :=
  perm (phaseLayout A B m) * onRight A (onRight B (wordHadamards m))

theorem loadCoin_iso (m : ℕ) : IsIso (loadCoin A B m) :=
  (perm_iso _).mul (((wordHadamards_gates m).iso.onRight B).onRight A)

theorem loadCoin_adjoint (m : ℕ) : IsIso (loadCoin A B m)ᴴ := by
  have he : (perm (phaseLayout A B m))ᴴ = perm (phaseLayout A B m).symm := by
    ext x y
    have hr : y = phaseLayout A B m x ↔ x = (phaseLayout A B m).symm y :=
      ((phaseLayout A B m).symm_apply_eq).symm.trans eq_comm
    simp [perm,hr,apply_ite (starRingEnd ℂ)]
  rw [loadCoin,conjTranspose_mul,he]
  exact (adj_iso (((wordHadamards_gates m).iso.onRight B).onRight A)).mul (perm_iso _)

theorem loadCoin_init (b : B) (m : ℕ) :
    loadCoin A B m * init A (b,(0:Word m)) =
      withPhaseRegister (init A b) (2^m) := by
  ext ⟨⟨x,c⟩,i⟩ y
  rw [loadCoin,Matrix.mul_assoc,perm_mul]
  let j := ZMod.finEquiv (2^m) i
  have he := congrFun (wordHadamards_apply m) j
  rw [mul_basis] at he
  dsimp only at he
  change (onRight A (onRight B (wordHadamards m)) * init A (b,(0:Word m))) (x,c,j) y = _
  rw [mul_init,onRight_apply,onRight_apply,he]
  by_cases hx : x=y <;> by_cases hc : c=b <;>
    simp [withPhaseRegister,Matrix.mul_apply,appendKet,init,flat,plus,sc,hx,hc,Fintype.sum_prod_type]

def ordinary (m : ℕ) (U : Sq ((A × B) × Fin (2^m))) : Sq (A × B × Word m) :=
  (loadCoin A B m)ᴴ * U * loadCoin A B m

theorem ordinary_iso {m : ℕ} {U : Sq ((A × B) × Fin (2^m))} (hu : IsIso U) :
    IsIso (ordinary m U) :=
  ((loadCoin_adjoint _).mul hu).mul (loadCoin_iso _)

theorem ordinary_bound {m : ℕ} (U : Sq ((A × B) × Fin (2^m))) (F : Sq A) (b : B) :
    let K := withPhaseRegister (init A b) (2^m)
    ‖ordinary m U * init A (b,(0:Word m)) - init A (b,(0:Word m)) * F‖ ≤
      ‖U * K - K * F‖ := by
  let L := loadCoin A B m
  let D := init A (b,(0:Word m))
  let K := withPhaseRegister (init A b) (2^m)
  have he : L * D = K := loadCoin_init b m
  have h : ordinary m U * D - D * F = Lᴴ * (U * K - K * F) := by
    rw [← he,Matrix.mul_sub,← Matrix.mul_assoc Lᴴ _ F,← Matrix.mul_assoc Lᴴ L D,
      (loadCoin_iso m).gram,Matrix.one_mul]
    simp only [ordinary,L,Matrix.mul_assoc]
  rw [h]
  exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (iso_op_le (loadCoin_adjoint _)))

end HexagonV2.Twice
