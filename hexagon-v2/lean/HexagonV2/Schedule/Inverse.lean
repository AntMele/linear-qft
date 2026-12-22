import HexagonV2.Schedule.Bounds

/-!
# Reversing a scheduled list

The adjoint of a T gate uses seven T gates on its wire. Each original
layer expands to at most seven layers even when several T gates occur
in it.
-/

noncomputable section
namespace HexagonV2.Schedule
open LinearQFT Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing

variable {n m k d t : ℕ} {S T : Finset (Fin n)} {x y : List (Gate n)}

open UnitaryQFT.Preprocessing.Binary

def area (x : List (Gate n)) := x.foldr (fun g r => touches g ∪ r) ∅

theorem area_le : area x ⊆ S ↔ Uses S x := by
  induction x with
  | nil => simp [area]
  | cons g x ih =>
    rw [show area (g::x) = touches g ∪ area x by rfl,Finset.union_subset_iff,ih,uses_cons]

theorem outside {a : Gate n} (h : ∀ b ∈ x, Disjoint (touches a) (touches b)) :
    Disjoint (area x) (touches a) := by
  induction x with
  | nil => simp [area]
  | cons g x ih =>
    obtain ⟨hg,hx⟩ := List.forall_mem_cons.mp h
    exact Finset.disjoint_union_left.mpr ⟨hg.symm,ih hx⟩

theorem placed_one (a : Gate n) : Placed (touches a) a.matrixᴴ 7 7 := by
  have hh : (inverse a).length ≤ 7 := by cases a <;> simp [inverse]
  refine ⟨inverse a,inverse_correct a,?_,hh,serial _ hh⟩
  cases a <;> simp [Uses,inverse]

theorem inverse_layer (h : Legal x) : Placed (area x) (run x)ᴴ (7*x.length) 7 := by
  induction x with
  | nil => simp only [run,conjTranspose_one]; exact Placed.idle _ _ _
  | cons g x ih =>
    obtain ⟨ho,hl⟩ := List.pairwise_cons.mp h
    rw [run,conjTranspose_mul,List.length_cons,Nat.mul_add,Nat.mul_one,
      show area (g::x) = area x ∪ touches g from Finset.union_comm _ _]
    exact (ih hl).beside (placed_one g) (outside ho)

theorem inverse_list (hx : Uses S x) (hd : Scheduled x d) :
    Placed S (run x)ᴴ (7*x.length) (7*d) := by
  induction d generalizing x with
  | zero =>
    obtain ⟨ls,rfl,_,he⟩ := hd
    simp at he
    subst ls
    simp only [List.flatten_nil,run,conjTranspose_one]
    exact Placed.idle _ _ _
  | succ d ih =>
    obtain ⟨a,b,rfl,ha,hb⟩ := uncons hd
    obtain ⟨h₁,h₂⟩ := uses_append.mp hx
    rw [run_append,conjTranspose_mul,List.length_append,add_comm a.length b.length,
      Nat.mul_add,Nat.mul_add,Nat.mul_one]
    exact (ih h₂ hb).seq ((inverse_layer ha).mono (area_le.mpr h₁) le_rfl le_rfl)

theorem Placed.inverse {U : Sq (Precision.Bits n)} (h : Placed S U k d) :
    Placed S Uᴴ (7*k) (7*d) := by
  obtain ⟨x,rfl,hx,hk,hd⟩ := h
  exact (inverse_list hx hd).mono (by exact fun _ h => h) (Nat.mul_le_mul_left _ hk) le_rfl

end HexagonV2.Schedule
