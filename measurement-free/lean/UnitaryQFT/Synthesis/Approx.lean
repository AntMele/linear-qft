import UnitaryQFT.Synthesis.Comparisons
import UnitaryQFT.Synthesis.Scalar

/-! Error propagation for implementations using separate work registers. -/
noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit
open scoped Matrix.Norms.L2Operator

variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A]
  [Reg B] [Fintype B] [DecidableEq B] {g h a : ℕ} {d e : ℝ} {X Y : Sq A}

def ApproxBlock (X : Sq A) (g : ℕ) (d : ℝ) : Prop :=
  ∃ V, Compiles V g ∧ ‖V - X‖ ≤ d

namespace ApproxBlock

theorem of_gate (h : Gates 3 X g a) : ApproxBlock X (max g a) 0 :=
  ⟨_,Compiles.of_gate h,by simp⟩

theorem mono (hx : ApproxBlock X g d) (hg : g ≤ h) (hd : d ≤ e) : ApproxBlock X h e := by
  obtain ⟨U,hu,hx⟩ := hx
  exact ⟨U,hu.mono hg,hx.trans hd⟩

theorem mul (hx : ApproxBlock X g d) (hy : ApproxBlock Y h e) (hY : ‖Y‖ ≤ 1) :
    ApproxBlock (X * Y) (g+h) (d+e) := by
  obtain ⟨U,hu,hx⟩ := hx
  obtain ⟨V,hv,hy⟩ := hy
  refine ⟨_,hu.mul hv,?_⟩
  rw [show U * V - X * Y = (U-X)*Y + U*(V-Y) by rw [sub_mul, mul_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hY).trans hx))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hu.contract).trans hy)))

theorem adjoint (hx : ApproxBlock X g d) : ApproxBlock Xᴴ g d := by
  obtain ⟨U,hu,hx⟩ := hx
  exact ⟨_,hu.adjoint,by rw [← conjTranspose_sub, l2_opNorm_conjTranspose]; exact hx⟩

theorem left (hx : ApproxBlock X g d) (D : Type) [Reg D] [Fintype D] [DecidableEq D] :
    ApproxBlock (onLeft X D) g d := by
  obtain ⟨U,hu,hx⟩ := hx
  have hd := (norm_nonneg _).trans hx
  exact ⟨_,hu.left D,(operator_error_iff _ _ hd).mp
    (((operator_error_iff _ _ hd).mpr hx).onLeft hd D)⟩

theorem view (hx : ApproxBlock X g d) {r : B ≃ A} (hr : Wiring r) :
    ApproxBlock (X.submatrix r r) g d := by
  obtain ⟨U,hu,hx⟩ := hx
  have hd := (norm_nonneg _).trans hx
  exact ⟨_,hu.view hr,(operator_error_iff _ _ hd).mp
    (((operator_error_iff _ _ hd).mpr hx).coords r r)⟩

theorem wire (hx : ApproxBlock X g d) {r c : B ≃ A} (hr : Wiring r) (hc : Wiring c) :
    ApproxBlock (X.submatrix r c) (3 * width B + g) d := by
  obtain ⟨U,hu,hx⟩ := hx
  have hd := (norm_nonneg _).trans hx
  exact ⟨_,hu.wire hr hc,(operator_error_iff _ _ hd).mp
    (((operator_error_iff _ _ hd).mpr hx).coords r c)⟩

theorem hide {X : Sq (A × B)} (hx : ApproxBlock X g d) :
    ApproxBlock (zeroBlock (init A (zeros B)) X) (g+width B) d := by
  obtain ⟨U,hu,hx⟩ := hx
  let J := init A (zeros B)
  have hj : ‖J‖ ≤ 1 := iso_op_le (init_iso _)
  refine ⟨_,hu.hide,?_⟩
  rw [zeroBlock,zeroBlock,← Matrix.sub_mul, ← Matrix.mul_sub,Matrix.mul_assoc]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_left (norm_nonneg _) hj).trans
    ((Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hj).trans hx))

theorem scale (hx : ApproxBlock X g d) {z : ℂ} (hz : ‖z‖ ≤ 1) (l : ℕ) :
    ApproxBlock (z • X) (1206*(l+7)+g) (1/(2:ℝ)^l + d) := by
  obtain ⟨_,⟨w,hw,U,hU,rfl⟩,hx⟩ := hx
  obtain ⟨V,hV,hv⟩ := complex_rescale hU hz l
  refine ⟨_,⟨_,by omega,V,hV.mono le_rfl (by omega),rfl⟩,?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z • zeroBlock (init A 0) U) _).trans
    (add_le_add hv ?_)
  rw [← smul_sub,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hx

end ApproxBlock
end UnitaryQFT
