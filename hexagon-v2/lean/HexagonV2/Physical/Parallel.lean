import HexagonV2.Physical.List
import HexagonV2.Simulation.Tensor

/-!
# Two circuits in parallel

Split the wire allocation at the same time as the data register.
All four potential intersections are excluded, including each
child's data against the other child's work wires.
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

def first (p : Place (A × B) n (a+b)) : Place A n a :=
  (Wired.fst p).left

def second (p : Place (A × B) n (a+b)) : Place B n b :=
  ((Wired.snd p).rename (Equiv.sumComm (Pos B) (Pos A))).left

omit [Fintype A] [DecidableEq A] in
theorem member {p : Place A n a} {i : Fin n} :
    i ∈ region p ↔ (∃ j, p.data j = i) ∨ ∃ j, p.aux j = i := by
  rw [in_region,Outside,not_and_or]
  simp only [not_forall,not_ne_iff]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem separate (p : Place (A × B) n (a+b)) :
    Disjoint (region (first p)) (region (second p)) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  rw [member] at hx hy
  rcases hx with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases hy with ⟨j,hj⟩|⟨j,hj⟩
  · have hh : p.data (.inr j) = p.data (.inl i) := hj
    cases p.one hh
  · exact p.sep (.inl i) (Fin.natAdd a j) hj.symm
  · exact p.sep (.inr j) (Fin.castAdd b i) hj
  · exact Wired.sep p i j hj.symm

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem subregion (p : Place (A × B) n (a+b)) :
    region (first p) ∪ region (second p) ⊆ region p :=
  Finset.union_subset
    (subset (fun _ hk => ⟨fun i => hk.1 (.inl i),fun j => hk.2 (Fin.castAdd b j)⟩))
    (subset (fun _ hk => ⟨fun i => hk.1 (.inr i),fun j => hk.2 (Fin.natAdd a j)⟩))

theorem Builds.tensor {W : Sq B} (hu : Builds U g d) (hv : Builds W h d) :
    Builds (U ⊗ₖ W) (g+h) d := by
  obtain ⟨c,hu,hc,pc⟩ := hu
  obtain ⟨r,hv,hr,pr⟩ := hv
  rw [← Simulation.tensor_mul]
  refine ⟨_,(hu.left B).seq (hv.right A),Nat.add_le_add hc hr,?_⟩
  intro N p
  simp only [Wired.seq,run_append]
  exact ((pc (first p)).beside (pr (second p)) (separate p)).mono (subregion p) le_rfl le_rfl

end HexagonV2.Physical
