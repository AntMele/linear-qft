import HexagonV2.Physical.Dilation
import HexagonV2.Words.Finish

/-!
# Bounds on the zero block of a scheduled list
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

open HexagonV2.Simulation HexagonV2.Boost
open scoped Matrix.Norms.L2Operator
variable {η ε z : ℝ} {q r c k : ℕ}

theorem Builds.contract (h : Builds U g d) : ‖U‖ ≤ 1 := by
  obtain ⟨a,M,_,_,hm,rfl⟩ := h.dilate
  exact zeroBlock_contract (init_iso _) hm

theorem Builds.restrict {M : Sq (A × B)} (h : Builds M g d) :
    Builds (zeroBlock (init A (zeros B)) M) (g+width B) d := by
  convert h.hide using 1
  ext i j
  exact Taylor.init_entry _ _ _ _

theorem Approx.block (h : Approx U g d η) :
    ∃ V, Builds V (2*g) d ∧ ‖V-U‖ ≤ η := by
  obtain ⟨D,⟨R,hz,hw,k⟩,hD⟩ := h
  letI : Reg D.Work := R
  refine ⟨_,k.restrict.mono (by omega) le_rfl,?_⟩
  have he := compressed_approx (J:=(1:Sq A)) (isIso_gram _ (by simp)) (Device.sim hD)
  rw [← hz]
  simpa only [zeroBlock,Matrix.mul_one,conjTranspose_one,Matrix.one_mul] using he

theorem Builds.normalize (H : Control) (hn : Limits n q)
    (hu : Builds U (k*n) (k*q)) (hv : IsIso V)
    (hr : 2*r+7 ≤ c*n) (hz : z ∈ Set.Icc (1/2:ℝ) 1)
    (he : ‖U - (z:ℂ) • V‖ ≤ 1/2^(2*r+6)) :
    Approx V (Words.embedRate H c k*n) (Words.embedRate H c k*q) (1/2^r) := by
  obtain ⟨a,M,ha,hm,hi,rfl⟩ := hu.dilate
  exact Words.final_round H hn hm hi hv (by rw [width_word,add_mul]; omega)
    (by rw [add_mul]; omega) hz he

end HexagonV2.Physical
