import LinearQFT.Quantum.Density
import LinearQFT.Paper.Reuse

/-!
The tensor identity from Section V. The first state can already include
an arbitrary reference register. The second matrix may be a difference
of correlated resource states.
-/

namespace LinearQFT

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] {X : Sq A}

theorem flip_tensor (X : Sq A) (Y : Sq B) :
    (Process.single (perm (Equiv.prodComm A B))).act (tensor X Y) = tensor Y X := by
  ext ⟨i,j⟩ ⟨u,v⟩
  rw [Process.single_act,perm_conj,tensor_entry]
  exact mul_comm _ _

theorem Density.tensor_left (h : Density X) (Y : Sq B) (d : ℝ) :
    TraceLE (LinearQFT.tensor X Y) d ↔ TraceLE Y d := by
  rw [← h.tensor Y d]
  constructor
  · intro hx
    rw [← flip_tensor]
    exact (Process.TP.single (perm_iso _)).contract hx
  · intro hx
    rw [← flip_tensor]
    exact (Process.TP.single (perm_iso _)).contract hx

theorem resource_error (h : Density X) {Y Z : Sq B} {d : ℝ} (hd : TraceLE (Y-Z) d)
    {F : Process (A × B) C} (hf : F.TP) :
    TraceLE (F.act (tensor X Y) - F.act (tensor X Z)) d := by
  have he : tensor X Y - tensor X Z = tensor X (Y-Z) := by
    ext ⟨i,j⟩ ⟨u,v⟩
    simp [tensor_entry,mul_sub]
  rw [← Process.act_sub,he]
  exact hf.contract ((h.tensor_left _ _).mpr hd)

end LinearQFT
