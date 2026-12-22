import HexagonV2.Depth.Gates
import UnitaryQFT.Classical.RelocateCorrect

/-!
# Gates on a specified set of wires

The region includes controls, targets and temporary wires. A gate
commutes with a list supported on a disjoint region.
-/

noncomputable section
namespace HexagonV2.Schedule
open LinearQFT Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing

variable {n m k d t : ℕ} {S T : Finset (Fin n)} {x y : List (Gate n)}

def Uses (S : Finset (Fin n)) (x : List (Gate n)) :=
  ∀ a ∈ x, touches a ⊆ S

@[simp] theorem uses_nil (S : Finset (Fin n)) : Uses S [] := by simp [Uses]

@[simp] theorem uses_cons {g : Gate n} :
    Uses S (g::x) ↔ touches g ⊆ S ∧ Uses S x := by simp [Uses]

@[simp] theorem uses_append : Uses S (x ++ y) ↔ Uses S x ∧ Uses S y := by
  simp [Uses,or_imp,forall_and]

theorem Uses.mono (h : Uses S x) (h' : S ⊆ T) : Uses T x :=
  fun i hi => (h i hi).trans h'

theorem Uses.commute_one (h : Uses S x) {a : Gate n} (ha : touches a ⊆ T)
    (ht : Disjoint S T) : run x * a.matrix = a.matrix * run x := by
  induction x with
  | nil => simp [run]
  | cons g x ih =>
    obtain ⟨hg,hx⟩ := uses_cons.mp h
    rw [run,Matrix.mul_assoc,((gate_support g).mono hg).commute ((gate_support a).mono ha) ht,
      ← Matrix.mul_assoc,ih hx,Matrix.mul_assoc]

theorem Uses.commute (h : Uses S x) (k : Uses T y) (ht : Disjoint S T) :
    run x * run y = run y * run x := by
  induction y with
  | nil => simp [run]
  | cons g y ih =>
    obtain ⟨hg,hy⟩ := uses_cons.mp k
    rw [run,← Matrix.mul_assoc,ih hy,Matrix.mul_assoc,h.commute_one hg ht,Matrix.mul_assoc]

theorem legal_merge (hx : Uses S x) (hy : Uses T y) (ht : Disjoint S T)
    (hl : Legal x) (hr : Legal y) : Legal (x ++ y) :=
  List.pairwise_append.mpr ⟨hl,hr,fun a ha b hb => ht.mono (hx a ha) (hy b hb)⟩

theorem touches_relocate (e : Fin m ↪ Fin n) (g : Gate m) :
    touches (g.relocate e) = (touches g).map e := by
  cases g <;> simp [Gate.relocate,touches]

theorem uses_relocate (e : Fin m ↪ Fin n) (gs : List (Gate m)) :
    Uses (univ.map e) (gs.map (Gate.relocate e)) := by
  intro g h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  rw [touches_relocate]
  exact map_subset_map.mpr (subset_univ _)

end HexagonV2.Schedule
