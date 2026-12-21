import Bridge.Output

/-! The compiled circuit as a process on the original data register. -/
noncomputable section
namespace LinearQFT.Bridge
open Matrix QAlgorithms ConstOverheadCompile.Main AdaptiveCircuit

/-- Each Kraus operator is indexed by the final workspace string and the
position of a path in the circuit's Kraus list, preserving repeated paths. -/
def asProcess {n a : ℕ} (C : AdaptiveCircuit CliffordT (n+a)) : Process (Word n) (Word n) :=
  ⟨Qubits a × Fin C.krausList.length, fun ⟨j,i⟩ =>
    (ancillaCompress (n := n) (C.krausList.get i) j).submatrix (bitsEquiv n) (bitsEquiv n)⟩

private theorem sum_paths {α β : Type} [AddCommMonoid β] (l : List α) (f : α → β) :
    (l.map f).sum = ∑ i, f (l.get i) := by
  calc
    _ = ((List.ofFn l.get).map f).sum := by rw [List.ofFn_get]
    _ = _ := by rw [List.map_ofFn, Fin.sum_ofFn]; rfl

/-- The two channel descriptions agree on every matrix, for every reference dimension. -/
theorem asProcess_native {n a m : ℕ} (C : AdaptiveCircuit CliffordT (n+a)) (X : Mtx m n) :
    native (asProcess C) m X = C.dataChannelRef m X := by
  unfold native asProcess dataChannelRef
  rw [Fintype.sum_prod_type]
  simp only [sum_paths, toBits, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]

end LinearQFT.Bridge
