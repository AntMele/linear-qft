import HexagonV2.Twice.Coin
import HexagonV2.Correction.Normalize
import HexagonV2.Physical.Phase

/-!
# Moving amplification to registers initialized at zero

Conjugating by the preparation of the uniform register changes
the two reflections into ordinary tests for all-zero work bits.
-/

noncomputable section
namespace HexagonV2.Boost
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Shifts
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Twice HexagonV2.Correction
open scoped ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] {m p a c k g d n q : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


variable {D : Type} [Fintype D] [DecidableEq D]

omit [DecidableEq A] in
theorem transport {W : Op B C} (h' : IsIso Wᴴ)
    (J : Op A B) (U : Sq C) :
    Wᴴ * amplify (W * J) U * W = amplify J (Wᴴ * U * W) := by
  have hw : W * Wᴴ = 1 := by simpa using h'.gram
  have hf : flipZero (W * J) = W * flipZero J * Wᴴ := by
    rw [flipZero,flipZero,conjTranspose_mul,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_one,hw,Matrix.mul_smul,Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  simp only [amplify,hf,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]

theorem ordinary_normalized (b : B) (V : Sq (A × B)) (p a : ℕ) :
    ordinary (p+1) (normalizedCircuit (init A b) V p a) =
      amplify (init A (b,(0:Word (p+1))))
        (ordinary (p+1) (applyPhase V (signs p a))) := by
  unfold normalizedCircuit ordinary
  rw [← loadCoin_init (A:=A) b (p+1)]
  exact transport (loadCoin_adjoint (A:=A) (B:=B) (p+1)) _ _

theorem acted_entry (U : Sq C) (v : Fin n → ℂ) (i j : C) (x y : Fin n) :
    applyPhase U v (i,x) (j,y) = U i j * diagonal v x y := by
  simp [applyPhase,Matrix.mul_apply,Fintype.sum_prod_type,onRight_apply,onLeft_apply,
    mul_ite,mul_comm]

theorem coin_word (U : Sq (A × B)) (v : Fin (2^m) → ℂ) :
    reorder (phaseLayout A B m) (applyPhase U v) =
      reorder (Equiv.prodAssoc A B (Word m)).symm
        (U ⊗ₖ diagonal (fun x : Word m => v ((ZMod.finEquiv (2^m)).symm x))) := by
  ext ⟨i,u,x⟩ ⟨j,w,y⟩
  rw [reorder_entry,reorder_entry]
  let e := (ZMod.finEquiv (2^m)).toEquiv.symm
  change applyPhase U v ((i,u),e x) ((j,w),e y) = U (i,u) (j,w) *
    diagonal (fun z => v (e z)) x y
  rw [acted_entry]
  simp [diagonal_apply]

omit [Fintype A] [Fintype B] in
theorem perm_adj (e : A ≃ B) : (perm e)ᴴ = perm e.symm := by
  ext x y
  have h : y = e x ↔ x = e.symm y := (e.symm_apply_eq).symm.trans eq_comm
  simp [perm,h,apply_ite (starRingEnd ℂ)]

theorem coin_changes (W : Sq ((A × B) × Fin (2^m))) :
    let H := onRight A (onRight B (wordHadamards m))
    ordinary m W = Hᴴ * reorder (phaseLayout A B m) W * H := by
  simp only [ordinary,loadCoin,conjTranspose_mul,perm_adj,reorder,Matrix.mul_assoc]

end HexagonV2.Boost
