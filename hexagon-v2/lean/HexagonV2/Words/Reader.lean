import HexagonV2.Words.Batch

/-!
# Reading a Fourier label with one short transform

We use a shift and a preparation in reverse. The copy of the label in
the probe register is used only as the control of a bitwise XOR.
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

abbrev Single (s : ℕ) := ListWord Unit s

theorem single_width (s : ℕ) : width (Single s) = s := by
  simp [Single,ListWord,width_array,width_word]

theorem single_plus (hs : s ≤ 2*q) (hq : 0 < q) :
    Builds (plusWords Unit s) (18*q) (18*q) := by
  simpa using PassCost.plus_words Unit hs hq

omit [Fintype A] in
theorem realize_perm {e : Equiv.Perm A} (h : Moves (fun x => e x) g d) :
    Builds (perm e) g d := by
  exact h.builds

theorem sub_first (B : Type) [Fintype B] [Reg B] [DecidableEq B]
    (hs : s ≤ 2*q) (hq : 0 < q) :
    Builds (perm (probeShift (Single s) B)) (5600*q) (5600*q) := by
  have hh := (((sub_rows Unit s).view (Wiring.comm _ _)).left B).view
    (Wiring.assoc _ _ B).symm
  apply realize_perm
  apply (hh.change (fun _ => rfl)).mono <;> first | omega | simp only [Fintype.card_unit,one_mul]; omega

theorem add_first (B : Type) [Fintype B] [Reg B] [DecidableEq B]
    (hs : s ≤ 2*q) (hq : 0 < q) :
    Builds (perm (plusFirst (Single s) B)) (800*q) (800*q) := by
  have hh := ((add_rows Unit s).left B).view (Wiring.assoc _ _ B).symm
  apply realize_perm
  apply (hh.change (fun _ => rfl)).mono <;> first | omega | simp only [Fintype.card_unit,one_mul]; omega

theorem reader_cost {U : Sq (Single s × B)} (hu : Builds U (k*q) (k*q))
    (hs : s ≤ 2*q) (hq : 0 < q) :
    Builds (reader U) ((5618+7*k)*q) ((5618+7*k)*q) := by
  have h := ((((single_plus hs hq).left B).right (Single s)).seq (sub_first B hs hq)).seq
    (hu.adjoint.right (Single s))
  exact h.mono (by ring_nf; omega) (by ring_nf; omega)

private def copyLayout (A B C D : Type) : ((A × B × C) × D) ≃ ((A × C) × B × D) where
  toFun z := ((z.1.1,z.1.2.2),(z.1.2.1,z.2))
  invFun z := ((z.1.1,(z.2.1,z.1.2)),z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem copyLayout_layout (A B C D : Type) [Reg A] [Reg B] [Reg C] [Reg D] :
    Wiring (copyLayout A B C D) := by
  rintro ((k|k)|(k|k))
  · exact ⟨Sum.inl (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr (Sum.inr k)),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inr k,fun _ => rfl⟩

theorem copy_out (B : Type) [Reg B] [Fintype B] [DecidableEq B] (hs : s ≤ 2*q) (hq : 0 < q) :
    Builds (perm (xorEstimate (fun z : Single s × Single s × B => z.2.1))) (18*q) (18*q) := by
  have hh := ((duplicate (Single s)).right (Single s × B)).view
    (copyLayout_layout (Single s) (Single s) B (Single s))
  apply realize_perm
  apply (hh.change (fun _ => rfl)).mono
  · rw [single_width]; omega
  · omega

def price (k : ℕ) := 8*(5618+7*k)+18

theorem clear_cost {U : Sq (Single s × B)} (hu : Builds U (k*q) (k*q))
    (hs : s ≤ 2*q) (hq : 0 < q) :
    Builds (clear (reader U) (fun z => z.2.1)) (price k*q) (price k*q) := by
  have h := reader_cost hu hs hq
  have he := (h.left (Single s)).seq ((copy_out B hs hq).seq (h.adjoint.left (Single s)))
  exact he.mono (by unfold price; ring_nf; omega) (by unfold price; ring_nf; omega)

end HexagonV2.Words
