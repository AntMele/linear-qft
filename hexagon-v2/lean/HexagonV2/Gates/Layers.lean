import UnitaryQFT.Classical.Gate

/-! # Parallel time for an instruction list

A layer is legal only if all its gates use disjoint sets of physical
wires. This includes controls and work qubits. Concatenation is in
time order, exactly as for `Preprocessing.run`.
-/
namespace HexagonV2
open UnitaryQFT.Preprocessing

variable {w : ℕ}

def touches : Gate w → Finset (Fin w)
  | .H i | .T i => {i}
  | .CNOT i j _ => {i,j}

theorem touches_le (g : Gate w) : (touches g).card ≤ 2 := by
  cases g with
  | H | T => simp [touches]
  | CNOT i j h => simp [touches,h]

def Legal (layer : List (Gate w)) :=
  layer.Pairwise (fun g h => Disjoint (touches g) (touches h))

def Scheduled (l : List (Gate w)) (d : ℕ) : Prop :=
  ∃ layers : List (List (Gate w)), layers.flatten = l ∧
    (∀ layer ∈ layers, Legal layer) ∧ layers.length ≤ d

theorem serial (l : List (Gate w)) {d : ℕ} (h : l.length ≤ d) : Scheduled l d := by
  refine ⟨l.map (fun g => [g]),?_,?_,by simpa using h⟩
  · clear h
    induction l with
    | nil => rfl
    | cons g l ih => simp only [List.map_cons,List.flatten_cons,ih,List.singleton_append]
  · intro layer hl
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hl
    exact List.pairwise_singleton _ _

end HexagonV2
