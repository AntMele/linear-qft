import HexagonV2.Physical.Approx

/-!
# Printing the scheduled circuit without losing precision

The zero block determines the Gram matrix of the difference from a
fixed target isometry. This gives exactly the same joint error before
and after printing a list, without introducing a square root.
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

open HexagonV2.Simulation
open scoped Matrix.Norms.L2Operator

omit [Reg A] [Reg B] [DecidableEq B] in
theorem joint_gram {J : Op A B} {W : Sq B} (hj : IsIso J) (hw : IsIso W)
    (hv : IsIso V) :
    ‖W * J - J * V‖^2 =
      ‖(1 - (zeroBlock J W)ᴴ * V) - (Vᴴ * zeroBlock J W - 1)‖ := by
  rw [sq,← Matrix.l2_opNorm_conjTranspose_mul_self,conjTranspose_sub,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,(hw.mul hj).gram,(hj.mul hv).gram]
  simp only [zeroBlock,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [Fintype A] [DecidableEq A] in
theorem list_block (e : Pos A ≃ Fin n) (l : List (Gate (n+a))) :
    zeroBlock (loadWith e a) (run l) =
      (run l).submatrix (config e a) (config e a) := by
  ext i j
  simp [zeroBlock,loadWith,Matrix.mul_apply,move,ite_mul,mul_ite,
    apply_ite (starRingEnd ℂ)]

variable {η ε : ℝ}

theorem Approx.printed (h : Approx V g d η) (e : Pos A ≃ Fin n) (hε : 2*η ≤ ε) :
    ∃ (a : ℕ) (l : List (Gate (n+a))), a ≤ 2*g ∧ l.length ≤ 2*g ∧
      Scheduled l d ∧ Meets l e V ε := by
  obtain ⟨D,⟨R,hd,hw,hb⟩,hs⟩ := h
  letI : Reg D.Work := R
  obtain ⟨a,l,ha,hg,ht,hu⟩ := hb.hide.list e
  have he : zeroBlock (loadWith e a) (run l) =
      zeroBlock (init A D.blank) D.unitary := by
    rw [list_block,hu,hd]
    ext x y
    rw [Taylor.init_entry]; rfl
  have hv := hs.ideal
  have hj : ‖run l * loadWith e a - loadWith e a * V‖ ≤ ε/2 := by
    apply le_trans _ (show η ≤ ε/2 by linarith)
    apply le_trans _ ((operator_error_iff _ _ hs.nonneg).mp hs.error)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [joint_gram (loadWith_iso e a) (run_iso l) hv,joint_gram (init_iso _) hs.actual hv,he]
  have ht' := (Process.TP.single ((run_iso l).mul (loadWith_iso e a))).seq (discard_load e a).tp
  have hh := (discard_load e a).diamond (loadWith_iso e a) (run_iso l) hv hj
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  exact ⟨a,l,by omega,by omega,ht,hj,ht',hh⟩

end HexagonV2.Physical
