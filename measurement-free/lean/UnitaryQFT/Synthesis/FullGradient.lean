import UnitaryQFT.Synthesis.TruncatedCost
import UnitaryQFT.Synthesis.ScalarRotation

/-! When the gradient covers the full transform, all lower bits of one
stage form a shifted copy of the input word. A single controlled
subtraction therefore applies the entire stage. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT LinearQFT.Circuit Finset Matrix Scalar

variable {p w : ℕ}

private theorem full_band (h : p+1 ≤ w) (x : Word p) :
    band w p (bitsEquiv p x) = scaled w (p+1) x.val := by
  rw [band,Nat.sub_eq_zero_of_le h,Nat.Ico_zero_eq_range]
  conv_rhs => rw [scaled,← binary_word x,Nat.cast_sum,Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [low,dif_pos i.isLt,bitsEquiv_apply,bit,digit_if,scaled]
  have hi : w - (p + 1 - i.val) = w - (p+1) + i.val := by omega
  rw [hi,pow_add]
  cases x.val.testBit i.val <;> simp

private theorem full_projection (h : p+1 ≤ w) : Projection (band w p : Bits p → Word w) := by
  have hp : Projection (fun x : Bits p => (bitsEquiv p).symm x) := by
    intro i
    refine .inr ⟨(i,()),fun x => ?_⟩
    exact congrFun ((bitsEquiv p).apply_symm_apply x) i
  have he : (band w p : Bits p → Word w) = fun x => scaled w (p+1) ((bitsEquiv p).symm x).val := by
    funext x
    simpa only [Equiv.apply_symm_apply] using full_band h ((bitsEquiv p).symm x)
  rw [he]
  exact (Projection.scaledWord p w (p+1)).comp hp

private theorem full_stage (h : p+1 ≤ w) :
    ∃ V : Sq ((Bool × Bits p) × Word w), Gates 3 V (40*(45*w+1)) (w+2) ∧
      V * appendKet (Bool × Bits p) (gradientState w) =
        appendKet (Bool × Bits p) (gradientState w) * stage w p := by
  have hs : Reversible 3 (fun z : Bits p × Word w => (z.1,z.2 - band w p z.1))
      (45*w+1) (w+1) := (projected_add le_rfl (full_projection h)).inverse (fun z => by simp)
  let f (z : Bool × Bits p) := if z.1 then band w p z.2 else 0
  have ht : Reversible 3 (fun z : (Bool × Bits p) × Word w => (z.1,z.2 - f z.1))
      (40*(45*w+1)) (w+2) := by
    apply ((ctrl_cost hs.gate).view (Wiring.assoc _ _ _)).congr
    ext ⟨⟨a,x⟩,y⟩ ⟨⟨b,t⟩,u⟩
    cases a <;> cases b <;> simp [ctrl,branches_apply,Matrix.one_apply,move,f]
  exact ⟨_,ht.gate,by simpa only [stage,f,apply_ite χ,χ_zero] using kick_sub f⟩

theorem full_gradient (h : p ≤ w) :
    ∃ W : Sq (Bits p × Word w), Gates 3 W (p*(2000*w+50)) (w+2) ∧
      W * appendKet (Bits p) (gradientState w) = appendKet (Bits p) (gradientState w) * forward w p := by
  induction p with
  | zero =>
    have he : forward w 0 = 1 := by
      ext x y
      rw [Subsingleton.elim x y, one_apply_eq]
      simp [forward]
    exact ⟨1,Gates.skip.mono (Nat.zero_le _) (Nat.zero_le _),by rw [he,Matrix.one_mul,Matrix.mul_one]⟩
  | succ p ih =>
    obtain ⟨U,hU,hu⟩ := ih (by omega)
    obtain ⟨V,hV,hv⟩ := full_stage h
    let B := Bool × Bits p
    let J := appendKet B (gradientState w)
    have hW := (hU.right Bool).view (Wiring.assoc Bool (Bits p) (Word w))
    have hw : (onRight Bool U).submatrix (Equiv.prodAssoc Bool (Bits p) (Word w))
        (Equiv.prodAssoc Bool (Bits p) (Word w)) * J = J * onRight Bool (forward w p) := by
      apply WithGradient.entries.mpr
      rintro ⟨b,x⟩ t ⟨c,y⟩
      by_cases hh : b = c <;> simp [onRight_apply,hh,WithGradient.entries.mp hu]
    let H := onLeft hadamard (Bits p)
    have hh : onLeft H (Word w) * J = J * H := by
      apply WithGradient.entries.mpr
      intro x t y
      simp [onLeft_apply,mul_comm]
    have hc := (hW.mul hV).mul (((Gates.H (P := 3)).left (Bits p)).left (Word w))
    let Z := ((onRight Bool U).submatrix (Equiv.prodAssoc Bool (Bits p) (Word w))
      (Equiv.prodAssoc Bool (Bits p) (Word w)) * V) * onLeft H (Word w)
    have hz : Z * J = J * (forward w (p+1)).submatrix (split p) (split p) := by
      change V * J = J * stage w p at hv
      unfold Z
      rw [one_step,Matrix.mul_assoc,hh,← Matrix.mul_assoc,
        Matrix.mul_assoc _ V J,hv,← Matrix.mul_assoc,hw]
      simp only [Matrix.mul_assoc,H]
    refine ⟨_,(hc.view ((split_wire p).symm.prod (Wiring.refl _))).mono ?_ ?_,
      WithGradient.entries.mpr ?_⟩
    · rw [Nat.succ_mul p]
      omega
    · omega
    intro x t y
    have he := WithGradient.entries.mp hz ((split p).symm x) t ((split p).symm y)
    simp only [submatrix_apply,Equiv.apply_symm_apply] at he
    exact he

end UnitaryQFT.Readout
