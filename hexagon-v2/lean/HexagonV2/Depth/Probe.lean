import HexagonV2.Depth.Cone
import HexagonV2.Gates.Physical

/-! # The single-output test survives pruning the circuit. -/
noncomputable section
namespace HexagonV2
open Matrix LinearQFT LinearQFT.Circuit
open UnitaryQFT UnitaryQFT.Preprocessing UnitaryQFT.Precision

variable {A : Type} [Reg A] {w a : ℕ} (e : Pos A ≃ Fin w)

/-- Physical address of a data wire, independent of all work contents. -/
def address (e : Pos A ≃ Fin w) (a : ℕ) (i : Pos A) :=
  finSumFinEquiv (Sum.inl (e i) : Fin w ⊕ Fin a)

theorem read_address (i : Pos A) (x : A × Word a) :
    (splitWires e a).symm x (address e a i) = atBit x.1 i := by
  simp [splitWires,address]

theorem flip_address (p : Probe A) (x : A × Word a) :
    (splitWires e a).symm ((p.left (Word a)).flip x) =
      Precision.toggle (address e a p.wire) ((splitWires e a).symm x) := by
  funext j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
  cases i with
  | inl i =>
    obtain ⟨i,rfl⟩ := e.surjective i
    change (splitWires e a).symm (p.flip x.1,x.2) (address e a i) =
      Precision.toggle _ _ (address e a i)
    by_cases h : i = p.wire
    · subst i; rw [toggle_self,read_address,read_address,p.change]
    · rw [toggle_other (by simpa [address] using h),read_address,read_address,p.fixed _ _ h]
  | inr i =>
    rw [toggle_other (by unfold address; exact fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h))]
    simp [splitWires,Probe.left]

variable [Fintype A] [DecidableEq A]

omit [Fintype A] in
theorem view_probe (p : Probe A) :
    onLeft p.op (Word a) = (probeAt (address e a p.wire)).submatrix
      (splitWires e a).symm (splitWires e a).symm := by
  rw [← Probe.left_op]
  ext x y
  simp only [Probe.op,submatrix_apply,probeAt,of_apply,← flip_address,Equiv.apply_eq_iff_eq,
    read_address,Probe.left,at_inl]

theorem pull_probe (p : Probe A) (l : List (Gate (w+a))) :
    (physical e l)ᴴ * onLeft p.op (Word a) * physical e l =
      ((run l)ᴴ * probeAt (address e a p.wire) * run l).submatrix
        (splitWires e a).symm (splitWires e a).symm := by
  rw [view_probe e,physical,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]

theorem loss_pull {B : Type} [Fintype B] (U O : Sq B) (v : Ket B) :
    loss O (U *ᵥ v) = loss (Uᴴ * O * U) v := by
  rw [Precision.loss,Precision.loss,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc]

theorem prune_test {l : List (Gate (w+a))} {d : ℕ} (h : Scheduled l d) (p : Probe A) :
    ∃ k : List (Gate (w+a)), k.length + 1 ≤ 2^d ∧
      ∀ v, loss (onLeft p.op (Word a)) (physical e l *ᵥ v) =
        loss (onLeft p.op (Word a)) (physical e k *ᵥ v) := by
  obtain ⟨k,hk,he⟩ := prune h (address e a p.wire)
  refine ⟨k,hk,fun v => ?_⟩
  rw [loss_pull,loss_pull,pull_probe,pull_probe,he]

end HexagonV2
