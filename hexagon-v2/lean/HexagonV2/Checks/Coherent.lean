import HexagonV2.Checks.Kick

/-!
# Running the word tests in parallel

This is an isometry obtained by initializing all probes, subtracting
the transpose of the probe list from the data, and applying the inverse
of the available circuit to each probe. No measurement is made.
-/

noncomputable section
namespace HexagonV2.Checks
open HexagonV2.Overlap LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {s t : ℕ}

variable {B : Type} [DecidableEq B] [Fintype B] [DecidableEq I] [DecidableEq J]

def compareAll (E : Matrix J I ℤ) (b : B) (U : Sq (Word s × B)) :=
  onRight (ListWord I s) (LinearQFT.parallel (fun _ : J => Uᴴ)) * spread E s b

def response (b : B) (U : Sq (Word s × B)) (z : Word s) : Ket (Word s × B) :=
  Uᴴ *ᵥ testState b z

omit [Fintype B] in
theorem testState_entry (b : B) (v : Word s) (w : Word s × B) :
    testState b v w = onLeft (qft s) B w (v,b) := by
  simp [testState,onLeft,Matrix.one_apply]

theorem testState_len (b : B) (v : Word s) : len (testState b v) = 1 := by
  rw [show testState b v = onLeft (qft s) B *ᵥ basis (v,b) by
    funext w; rw [mul_basis,testState_entry]]
  rw [(qft_iso s).onLeft B,len_basis]

theorem response_len (b : B) {U : Sq (Word s × B)} (hu : IsIso U) (v : Word s) :
    len (response b U v) = 1 := by
  rw [response,adj_iso hu,testState_len]

theorem response_agree (b : B) (U : Sq (Word s × B)) (z y : Word s) :
    ‖response b U z (y,b)‖^2 = agree (coordinates (qft s) U) b z y := by
  rw [← inverse_agree]
  simp only [response,mulVec,dotProduct,testState_entry,Matrix.mul_apply]

theorem compare_iso (E : Matrix J I ℤ) (b : B) {U : Sq (Word s × B)}
    (hu : IsIso U) : IsIso (compareAll E b U) := by
  apply IsIso.mul ((LinearQFT.parallel_iso (fun _ : J => adj_iso hu)).onRight _)
  apply IsIso.mul (perm_iso _)
  apply append_iso
  simp [bundle_len,testState_len]

theorem compare_entries (E : Matrix J I ℤ) (b : B) (U : Sq (Word s × B))
    (x z : ListWord I s) (v : Probes J s B) :
    (compareAll E b U * transform I s) (x,v) z =
      transform I s x z * bundle (fun j => response b U (encode E z j)) v := by
  rw [compareAll,Matrix.mul_assoc]
  have hv := congrFun (LinearQFT.parallel_vec (fun _ : J => Uᴴ)
    (fun j => testState b (encode E z j))) v
  unfold response
  rw [← hv]
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,onRight_apply,ite_mul,zero_mul,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,mem_univ,if_true]
  simp only [mulVec,dotProduct,Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  rw [← Finset.mul_sum,← Matrix.mul_apply,spread_entries]
  ring

end HexagonV2.Checks
