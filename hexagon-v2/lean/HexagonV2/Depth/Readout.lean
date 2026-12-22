import HexagonV2.Depth.Target

/-!
# From a data-only channel guarantee to a test on the physical output

No joint operator bound and no assumption on the final work register is
needed. We may choose either output bit after inspecting the light cone.
-/
noncomputable section
namespace HexagonV2
open Matrix LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Precision (loss loss_diamond)

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {n a w : ℕ} {V : Sq A}
  {U : Sq (Fin (w+a) → Bool)} {ε : ℝ} (e : Pos A ≃ Fin w)

def dataChannel (e : Pos A ≃ Fin w) (U : Sq (Fin (w+a) → Bool)) :=
  (Process.single (U * loadWith e a)).seq (discardWork e a)

theorem data_error (hu : IsIso U) (hv : IsIso V)
    (hd : Process.diamond (dataChannel e U) (Process.single V) ≤ ε)
    {x : Ket A} (hx : len x = 1) :
    TraceLE ((readRight A (Word a)).act (pureState
      (perm (splitWires e a) *ᵥ U *ᵥ loadWith e a *ᵥ x)) - pureState (V *ᵥ x)) ε := by
  have ht : (dataChannel e U).TP := (Process.TP.single (hu.mul (loadWith_iso e a))).seq (discard_load e a).tp
  have h := ((Process.diamond_le ht (Process.TP.single hv) _).mp hd).noRef
    (TraceLE.normalized hx)
  rw [dataChannel,discardWork,Process.seq_act,Process.seq_act,Process.single_act,
    Process.single_act,Process.single_act,pure_evolve,pure_evolve,pure_evolve,
    ← mulVec_mulVec] at h
  exact h

theorem read_event (f : A → Bool) (p : (Fin (w+a) → Bool) → Bool)
    (hp : ∀ x, f (splitWires e a x).1 = p x) (v : Ket (Fin (w+a) → Bool)) :
    loss (onLeft (event f) (Word a)) (perm (splitWires e a) *ᵥ v) =
      loss (event p) v := by
  have he : onLeft (event f) (Word a) * perm (splitWires e a) =
      perm (splitWires e a) * event p := by
    ext ⟨y,z⟩ x
    rw [perm_mul,← move_perm,move_col]
    generalize hy : splitWires e a x = t
    obtain ⟨u,r⟩ := t
    have hm : (splitWires e a).symm (y,z) = x ↔ y = u ∧ z = r := by
      rw [Equiv.symm_apply_eq,hy,Prod.mk.injEq]
    simp only [onLeft_apply,event,diagonal_apply,hm,← hp,Equiv.apply_symm_apply]
    by_cases h : z = r <;> by_cases k : y = u <;> simp [h,k]
  rw [Precision.loss,Precision.loss,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,
    Matrix.mul_assoc,he,← Matrix.mul_assoc,(perm_iso _).gram,Matrix.one_mul]

theorem Target.readout (T : Target n V) (hu : IsIso U)
    (hd : Process.diamond (dataChannel e U) (Process.single V) ≤ ε)
    (i j : Fin n) (x : Word n) (b c : Bool) (hi : atBit (-x) i = b) (hj : atBit (-x) j = c) :
    loss (event (pairEvent (T.wire e a i) (T.wire e a j) b c))
      (U *ᵥ loadWith e a *ᵥ T.start x) ≤ ε/2 := by
  let f (z : A) := (atBit z (T.data i) == b) && (atBit z (T.data j) == c)
  have he : f (T.encode (-x)) = true := by simp [f,T.bitEq,hi,hj]
  have h := data_error e hu T.iso hd (T.norm_start x)
  rw [T.ideal] at h
  have hread (y : Fin (w+a) → Bool) :
      f (splitWires e a y).1 = pairEvent (T.wire e a i) (T.wire e a j) b c y := by
    unfold f pairEvent
    rw [← read_address e (T.data i),← read_address e (T.data j),Equiv.symm_apply_apply]
    rfl
  rw [← read_event e f _ hread]
  exact loss_diamond (event_iso f) (event_pass f _ he) (len_basis _) h

end HexagonV2
