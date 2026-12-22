import HexagonV2.Physical.Block

/-!
# Approximating a specified zero block

The intermediate target matrices may be contractions. Conditioning
on success is never used in the circuit or in the error bound.
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

open scoped Matrix.Norms.L2Operator
variable {η ε : ℝ} {M : Sq (A × B)}

def Close (U : Sq A) (g d : ℕ) (η : ℝ) :=
  ‖U‖ ≤ 1 ∧ ∃ V, Builds V g d ∧ ‖V-U‖ ≤ η

theorem Builds.close (h : Builds U g d) : Close U g d 0 :=
  ⟨h.contract,U,h,by simp⟩

theorem Approx.close (h : Approx U g d η) : Close U (2*g) d η :=
  ⟨iso_op_le h.iso,h.block⟩

namespace Close

theorem mono (hu : Close U g d η) (hg : g ≤ a) (hd : d ≤ b) (he : η ≤ ε) :
    Close U a b ε := by
  obtain ⟨h,V,hv,hk⟩ := hu
  exact ⟨h,V,hv.mono hg hd,hk.trans he⟩

theorem seq (hu : Close U g d η) (hv : Close V h t ε) :
    Close (V * U) (g+h) (d+t) (η+ε) := by
  obtain ⟨ku,X,hx,ax⟩ := hu
  obtain ⟨kv,Y,hy,ay⟩ := hv
  refine ⟨(norm_mul_le _ _).trans (mul_le_one₀ kv (norm_nonneg _) ku),_,hx.seq hy,?_⟩
  rw [← dist_eq_norm]
  apply (dist_triangle _ (Y * U) _).trans
  rw [dist_eq_norm,dist_eq_norm,← Matrix.mul_sub,← Matrix.sub_mul]
  exact add_le_add
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hy.contract).trans ax))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ku).trans ay))

theorem adjoint (hu : Close U g d η) :
    Close Uᴴ (7*g) (7*d) η := by
  obtain ⟨h,V,hv,hk⟩ := hu
  exact ⟨by rw [l2_opNorm_conjTranspose]; exact h,_,hv.adjoint,by
    rw [← conjTranspose_sub,l2_opNorm_conjTranspose]; exact hk⟩

theorem restrict (hu : Close M g d η) :
    Close (zeroBlock (init A (zeros B)) M) (g+width B) d η := by
  obtain ⟨h,V,hv,hk⟩ := hu
  have hc (X : Sq (A × B)) : ‖zeroBlock (init A (zeros B)) X‖ ≤ ‖X‖ := by
    have hh := iso_op_le (init_iso (A:=A) (zeros B))
    rw [zeroBlock,Matrix.mul_assoc]
    apply (l2_opNorm_mul _ _).trans
    rw [l2_opNorm_conjTranspose]
    exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans
      ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hh))
  exact ⟨(hc _).trans h,_,hv.restrict,by
    rw [zeroBlock,zeroBlock,← Matrix.sub_mul,← Matrix.mul_sub]
    exact (hc _).trans hk⟩

end Close

end HexagonV2.Physical
