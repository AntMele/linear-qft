import HexagonV2.Words.Amplify

/-!
# Final normalization of an approximate block

We keep all private registers until we test for zero. Thus a joint error
bound for the inner circuit suffices even for entangled inputs.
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


open HexagonV2.Erase HexagonV2.Arithmetic

open HexagonV2.Boost HexagonV2.Correction HexagonV2.PerWord
variable {c r : ℕ} {z : ℝ}

def finalRate (H : Control) (c k : ℕ) := boostRate H c k + 2*c

variable {n : ℕ}

theorem final_round {U : Sq (A × B)} (H : Control) (hn : Limits n q)
    (hu : Builds U (k*n) (k*q)) (hi : IsIso U) (hf : IsIso F)
    (hw : width B ≤ c*n) (hr : 2*r+7 ≤ c*n) (hz : z ∈ Set.Icc (1/2:ℝ) 1)
    (he : ‖zeroBlock (init A (zeros B)) U - (z:ℂ) • F‖ ≤ 1/2^(2*r+6)) :
    Approx F (finalRate H c k*n) (finalRate H c k*q) (1/2^r) := by
  let p := 2*r+6
  have hb := Boost.normalize H hn hu hw (p:=p) hr (acceptance p z)
  let V := PerWord.one U (zeros B) p z
  have hv : Builds V (finalRate H c k*n) (finalRate H c k*q) :=
    hb.mono (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have hs : width (B × Word (p+1)) ≤ finalRate H c k*n := by
    rw [width_prod,width_word,finalRate,add_mul,mul_assoc 2]
    unfold p
    omega
  have ha := normalized_joint (init_iso _) hi hf hz he
  refine ⟨_, realized_matrix (w:=(zeros B,(0:Word (p+1))))
    (by rw [zeros_prod,zeros_word]) hs hv,Device.ofMatrix_implements ?_⟩
  refine ⟨one_iso hi _ _ _,hf,by positivity,(operator_error_iff _ _ (by positivity)).mpr ?_⟩
  exact (ordinary_bound (normalizedCircuit (init A (zeros B)) U p (acceptance p z))
    F (zeros B)).trans (squared_to_joint ha)

def embedRate (H : Control) (c k : ℕ) := finalRate H (c+k) k

theorem finish_block {U : Sq (A × B)} (H : Control) (hn : Limits n q)
    (hu : Approx U (k*n) (k*q) η) (hf : IsIso F)
    (hw : width B ≤ c*n) (hr : 2*r+7 ≤ c*n) (hz : z ∈ Set.Icc (1/2:ℝ) 1)
    (he : η + ‖zeroBlock (init A (zeros B)) U - (z:ℂ) • F‖ ≤ 1/2^(2*r+6)) :
    Approx F (embedRate H c k*n) (embedRate H c k*q) (1/2^r) := by
  obtain ⟨D,⟨R,hd,hw',hb⟩,hs⟩ := hu
  letI : Reg D.Work := R
  apply final_round H hn hb.regroup (regroup_iso hs.actual) hf _ _ hz
  · have hh := hs.block (zeros B)
    rw [zeros_prod,← hd]
    rw [← dist_eq_norm]
    apply (dist_triangle _ (zeroBlock (init A (zeros B)) U) _).trans
    rw [dist_eq_norm,dist_eq_norm]
    exact (add_le_add hh le_rfl).trans he
  · rw [width_prod,add_mul]
    exact Nat.add_le_add hw hw'
  · rw [add_mul]; omega

end HexagonV2.Words
