import HexagonV2.Continuous.Local

/-!
# Embedding the discrete alphabet into arbitrary local gates

The support and full matrix together distinguish the three instruction
kinds. For a CNOT we can also recover its target from the bit that
changes. Consequently the embedding preserves the ordered list, each
layer test and the two-qubit count.
-/

noncomputable section
namespace HexagonV2.Continuous
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Precision (mix mix_apply)
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
  {w n m d a C : ℕ} {e : Pos A ≃ Fin w} {V : Sq A} {ε : ℝ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

private theorem H_ne_T (i j : Fin w) :
    (Gate.H i).matrix ≠ (Gate.T j).matrix := by
  let z : Precision.Bits w := fun _ => false
  let x := Function.update z i true
  have hx : x i = true := Function.update_self _ _ _
  have hxz : x ≠ z := fun he => by have h := (congrFun he i).symm.trans hx; contradiction
  intro he
  have hh := congrArg (fun M : Sq (Precision.Bits w) => M x z) he
  change (Gate.H i).matrix x z = (Gate.T j).matrix x z at hh
  rw [Gate.matrix,of_apply,hx,if_pos (show x = Function.update z i true from rfl),
    Gate.matrix,diagonal_apply_ne _ hxz] at hh
  simp [LinearQFT.hadamard,z,LinearQFT.sc] at hh

private theorem target_eq {i j k l : Fin w} {h : i ≠ j} {h' : k ≠ l}
    (hm : (Gate.CNOT i j h).matrix = (Gate.CNOT k l h').matrix) : j = l := by
  let x : Precision.Bits w := fun a => decide (a=i)
  let y := Function.update x j (x j ^^ x i)
  have he : x i = true := by simp [x]
  have hy : y j ≠ x j := by simp [y,he]
  have hu : (Gate.CNOT i j h).matrix y x = 1 := by rw [Gate.matrix,of_apply,if_pos rfl]
  rw [hm,Gate.matrix,of_apply] at hu
  split at hu
  · rename_i hz
    by_contra hn
    exact hy ((congrFun hz _).trans (Function.update_of_ne hn _ _))
  · norm_num at hu

private theorem distinguish {g h : Gate w} (hw : touches g = touches h)
    (hm : g.matrix = h.matrix) : g = h := by
  have hc := congrArg Finset.card hw
  cases g <;> cases h <;> simp only [touches,Finset.card_singleton] at hw hc
  · exact congrArg Gate.H (Finset.singleton_inj.mp hw)
  · exact (H_ne_T _ _ hm).elim
  · rename_i _ _ _ hij; simp [hij] at hc
  · exact (H_ne_T _ _ hm.symm).elim
  · exact congrArg Gate.T (Finset.singleton_inj.mp hw)
  · rename_i _ _ _ hij; simp [hij] at hc
  · rename_i _ _ hij _; simp [hij] at hc
  · rename_i _ _ hij _; simp [hij] at hc
  · rename_i i j hij k l hkl
    have := target_eq hm
    subst l
    have he : i ∈ ({k,j} : Finset (Fin w)) := hw ▸ Finset.mem_insert_self _ _
    have hi : i = k := by simpa [hij] using he
    subst k
    rfl

/-- The embedding keeps the actual output and control wire numbers. -/
def gate (w : ℕ) : Gate w ↪ AnyGate w where
  toFun g := realize (gate_support g) ((discreteModel w).iso g) (touches_le g)
  inj' := by
    intro g h he
    apply distinguish (congrArg AnyGate.wires he)
    have hg := congrArg AnyGate.action he
    rwa [realize_action,realize_action] at hg

@[simp] theorem gate_wires (g : Gate w) : (gate w g).wires = touches g := rfl

@[simp] theorem gate_action (g : Gate w) : (gate w g).action = g.matrix :=
  realize_action (gate_support g) ((discreteModel w).iso g) (touches_le g)

def gates (w : ℕ) : List (Gate w) ↪ List (AnyGate w) :=
  ⟨List.map (gate w),(gate w).injective.list_map⟩

theorem gates_length (l : List (Gate w)) : (gates w l).length = l.length :=
  List.length_map (gate w)

theorem run_gates (l : List (Gate w)) : (AnyGate.model w).eval (gates w l) = run l := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    change (AnyGate.model w).eval (gates w l) * (gate w g).action = _
    rw [ih,gate_action,run]

theorem legal_gates (l : List (Gate w)) :
    (gates w l).Pairwise (fun i j => Disjoint i.wires j.wires) ↔ Legal l :=
  List.pairwise_map

theorem gate_counts (l : List (Gate w)) :
    (AnyGate.model w).pairs (gates w l) = (discreteModel w).pairs l := by
  change ((l.map (gate w)).map _).sum = _
  rw [List.map_map]; rfl

end HexagonV2.Continuous
