import HexagonV2.Words.Reader

/-!
# Erasure with two calls to the product phase

The calls act on the whole list. Replacing them incurs two errors for
the entire list, independently of its length.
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

theorem input_layout (A B : Type) [Reg A] [Reg B] :
    Wiring (inputWires A B) := Wiring.comm A (A × B)

theorem swap_layout (A B : Type) [Reg A] [Reg B] :
    Wiring (switch A B) := by
  rintro (k|k|k)
  · exact ⟨Sum.inr (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inl k,fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr k),fun _ => rfl⟩

theorem swap_cost (B : Type) [Reg B] [Fintype B] [DecidableEq B] (hs : s ≤ 2*q) (hq : 0 < q) :
    Builds (perm (switch (Single s) B)) (54*q) (54*q) := by
  have hh := ((exchange (Single s)).left B).view (Wiring.assoc _ _ B).symm
  apply realize_perm
  apply (hh.change (fun _ => rfl)).mono
  · rw [single_width]; omega
  · omega

theorem finish_cost {U : Sq (Single s × B)} (hu : Builds U (k*q) (k*q))
    (hs : s ≤ 2*q) (hq : 0 < q) :
    Builds (finish U) ((price k+54)*q) ((price k+54)*q) := by
  rw [add_mul]
  have h := (clear_cost hu hs hq).reorder (input_layout (Single s) (Single s × B))
  convert h.seq (swap_cost (Single s × B) hs hq) using 1
  ext ⟨z,u,c⟩ ⟨x,y,b⟩
  simp only [perm_mul,reorder_entry,finish_entry]
  rfl

theorem Batch.pair {F : Sq (A × A)} (h : Batch I q F k η)
    (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    Batch I q (atPair B F) k η :=
  (h.left B).reorder (Wiring.assoc A A B).symm

def eraseRate (k l : ℕ) := 18+7*18+(800+(18+l+(price k+54))+7*l)

theorem erasure {U : Sq (Single s × B)} (hu : Builds U (k*q) (k*q))
    (hi : IsIso U) (hs : s ≤ 2*q) (hq : 0 < q)
    (phase : Batch I q (productPhase Unit s) l η) :
    Batch I q (eraseUnit U) (eraseRate k l) (η+η) := by
  have plus := Batch.direct I plus_iso (single_plus hs hq)
  have init := (plus.right (Single s)).seq phase
  have finish' := Batch.direct I (finish_iso hi) (finish_cost hu hs hq)
  have base' := (init.pair (Single s × B)).seq finish'
  have translated' := (Batch.direct I (perm_iso _) (add_first (Single s × Single s × B) hs hq)).seq
    (base'.right (Single s))
  have adjusted' := translated'.seq (phase.adjoint.pair (Single s × Single s × B))
  have h := plus.left (Single s × Single s × Single s × B)
  have hf := (h.seq (adjusted'.seq h.adjoint)).reorder
    (swap_layout (Single s) (Single s × Single s × B))
  apply hf.mono
  · unfold eraseRate; omega
  · simp

end HexagonV2.Words
