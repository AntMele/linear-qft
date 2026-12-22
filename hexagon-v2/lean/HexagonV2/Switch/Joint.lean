import HexagonV2.Switch.Run
import HexagonV2.Frame.Serial

/-!
# Control preserves the joint error

Including the private work register in the controlled operation makes
the zero branch exact. The cost of the new controls is proportional to
the number of wires and their distribution adds logarithmic depth.
-/

noncomputable section
namespace HexagonV2.Switch
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Listing HexagonV2.Physical HexagonV2.Schedule
open scoped Matrix.Norms.L2Operator
variable {A B C I : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] {c n N a d g k q : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

open HexagonV2.Simulation HexagonV2.Twice

theorem control {U : Sq A} {η : ℝ} (h : Approx U g d η) :
    Approx (ctrl U) (14000*(width A+g+1))
      (1800*(Nat.clog 2 (width A+2*g)+1)+75*d) η := by
  obtain ⟨D,⟨R,hz,hw,k⟩,hs⟩ := h
  letI : Reg D.Work := R
  have hh := (block_control k).view (Wiring.assoc Bool A D.Work)
  have he : width (A × D.Work) = width A + width D.Work := by simp
  have hc : Nat.clog 2 (width (A × D.Work)+g) ≤ Nat.clog 2 (width A+2*g) := by
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (le_trans (by omega) (Nat.le_pow_clog (by decide) (width A+2*g)))
  have hb : Builds (ctrlWork D.unitary) (14000*(width A+g+1))
      (1800*(Nat.clog 2 (width A+2*g)+1)+75*d) :=
    hh.mono (by omega) (by omega)
  refine ⟨_,realized_matrix hz (by omega) hb,Device.ofMatrix_implements
    ⟨?_,ctrl_iso hs.ideal,hs.nonneg,ctrl_joint hs.nonneg hs.error⟩⟩
  convert reorder_iso (Equiv.prodAssoc Bool A D.Work) (ctrl_iso hs.actual) using 1
  ext i j
  exact (reorder_entry (Equiv.prodAssoc Bool A D.Work) (ctrl D.unitary) i j).symm

def rate (c : ℕ) := 14000*(2+c)+1800*(1+2*c+3)+75*c

theorem bounds (n m c : ℕ) (hn : 0 < n) :
    14000*(n+c*(n+m)+1) ≤ rate c*(n+m) ∧
    1800*(Nat.clog 2 (n+2*(c*(n+m)))+1)+75*(c*(Nat.clog 2 (n+m)+1)) ≤
      rate c*(Nat.clog 2 (n+m)+1) := by
  have hl : Boost.Limits (n+m) (Nat.clog 2 (n+m)+1) :=
    ⟨by omega,by omega,(Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have hd := hl.clog (m:=n+2*(c*(n+m))) (c:=1+2*c)
    (by rw [add_mul,one_mul,mul_assoc]; omega)
  constructor
  · apply le_trans _ (Nat.mul_le_mul_right (n+m)
      (show 14000*(2+c) ≤ rate c by unfold rate; omega))
    rw [mul_assoc,add_mul]; omega
  · apply le_trans _ (Nat.mul_le_mul_right _
      (show 1800*(1+2*c+3)+75*c ≤ rate c by unfold rate; omega))
    rw [add_mul,mul_assoc,mul_assoc]
    omega

end HexagonV2.Switch
