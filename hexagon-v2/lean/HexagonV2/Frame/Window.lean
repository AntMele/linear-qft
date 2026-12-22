import HexagonV2.Arrange.Layer
import HexagonV2.Physical.Block
import HexagonV2.Correction.Parameters

/-!
# Preparing the offsets

Only the low bits of each offset receive Hadamards. On all other
bits the circuit acts as the identity.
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


theorem low_superposition (hi r : ℕ) :
    ∃ U : Sq (Word (hi+r)), Builds U (r*9) 9 ∧ IsIso U ∧
      ∀ x, U x 0 = window (2^(hi+r)) (2^r) x () := by
  let e := (joinEquiv hi r).symm
  have he := (Wiring.join hi r).symm
  have h := ((word_hadamards r).right (Word hi)).view he
  refine ⟨_,h,?_,?_⟩
  · have hh := reorder_iso e (((Shifts.wordHadamards_gates r).iso).onRight (Word hi))
    have eq : reorder e (onRight (Word hi) (Shifts.wordHadamards r)) =
        (onRight (Word hi) (Shifts.wordHadamards r)).submatrix e e := by
      ext i j; exact reorder_entry _ _ _ _
    rw [eq] at hh
    exact hh
  intro x
  obtain ⟨⟨a,b⟩,rfl⟩ := (joinEquiv hi r).surjective x
  have hz : (joinEquiv hi r).symm 0 = (0,0) := by
    simpa only [zeros_word,zeros_prod] using layout_zero he
  rw [Matrix.submatrix_apply,hz,Equiv.symm_apply_apply,onRight_apply,join_apply]
  have hv := congrFun (Shifts.wordHadamards_apply r) b
  rw [mul_basis] at hv
  have hj : (joinWord a b).val < 2^r ↔ a=0 := by
    have h0 : a.val = 0 ↔ a = 0 :=
      ⟨fun h => ZMod.val_injective _ (h.trans ZMod.val_zero.symm),by rintro rfl; simp⟩
    rw [← h0,← join_high a b,Nat.div_eq_zero_iff]
    simp
  simp only [window,of_apply,hj,hv,LinearQFT.plus,scale,sc,Nat.cast_pow,Nat.cast_ofNat]

theorem window_word (hr : r ≤ q) :
    ∃ U : Sq (Word q), Builds U (r*9) 9 ∧ IsIso U ∧
      ∀ x, U x 0 = window (2^q) (2^r) x () := by
  obtain ⟨hi,h⟩ := Nat.exists_eq_add_of_le hr
  rw [h,add_comm]
  exact low_superposition hi r

theorem window_bank (g : ℕ) (hr : r ≤ q) :
    ∃ U : Sq (In q g), Builds U (g*(r*9)) 9 ∧ IsIso U ∧
      U * init (Wide q (g+1)) (zeros (Row q g)) =
        Overlap.attach g (window (2^q) (2^r)) := by
  obtain ⟨T,ht,hi,hx⟩ := window_word hr
  have h := (ht.copies (Fin g)).right (Wide q (g+1))
  rw [Fintype.card_fin] at h
  refine ⟨_,h,(LinearQFT.parallel_iso (fun _ => hi)).onRight _,?_⟩
  ext ⟨y,k⟩ x
  rw [mul_init,onRight_apply]
  simp [Overlap.attach,LinearQFT.parallel,hx]

end HexagonV2.Frame
