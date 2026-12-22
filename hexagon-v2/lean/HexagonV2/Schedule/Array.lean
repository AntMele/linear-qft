import HexagonV2.Schedule.Grid

/-!
# A parallel array of physical circuits

Each row may have its own list. The array uses their combined number
of gates, with depth bounded by the largest individual depth.
-/

noncomputable section
namespace HexagonV2.Schedule
open LinearQFT Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing

variable {n m k d t : ℕ} {S T : Finset (Fin n)} {x y : List (Gate n)}
open LinearQFT.Circuit
variable {I : Type} [Fintype I] [DecidableEq I] (e : (I × Fin m) ≃ Fin n)


def wires (s : Finset I) := s.biUnion fun i => univ.map (row e i)

omit [Fintype I] [DecidableEq I] in
theorem apart {s : Finset I} {i : I} (hi : i ∉ s) :
    Disjoint (wires e s) (univ.map (row e i)) := by
  refine disjoint_left.mpr ?_
  intro j hj hk
  obtain ⟨a,ha,hu⟩ := mem_biUnion.mp hj
  obtain ⟨u,_,rfl⟩ := mem_map.mp hu
  obtain ⟨v,_,hv⟩ := mem_map.mp hk
  exact hi ((Prod.mk.inj (e.injective hv)).1.symm ▸ ha)

def segment (s : Finset I) (gs : I → List (Gate m)) :=
  LinearQFT.parallel (fun i => if i ∈ s then run (gs i) else 1)

theorem slice_correct (gs : I → List (Gate m)) (h : ∀ i, Scheduled (gs i) d)
    (s : Finset I) :
    ∃ U, Placed (wires e s) U (∑ i ∈ s, (gs i).length) d ∧
      U.submatrix (grid e) (grid e) = segment s gs := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨_,Placed.idle _ _ _,?_⟩
    simp [segment,parallel_one]
  | @insert i s hi ih =>
    obtain ⟨U,hu,he⟩ := ih
    have hh := hu.beside (place (row e i) (h i)) (apart e hi)
    refine ⟨run ((gs i).map (Gate.relocate (row e i))) * U,?_,?_⟩
    · simpa only [wires,biUnion_insert,Finset.union_comm,sum_insert hi,add_comm]
        using hh
    · rw [← Matrix.submatrix_mul_equiv _ _ (grid e) (grid e) (grid e),he,row_correct,
        just,segment,segment,parallel_mul]
      congr 1; funext j
      by_cases hj : j = i
      · subst j; simp [hi]
      · simp [hj]

theorem array (gs : I → List (Gate m)) (h : ∀ i, Scheduled (gs i) d) :
    ∃ L : List (Gate n), L.length ≤ ∑ i, (gs i).length ∧ Scheduled L d ∧
      (run L).submatrix (grid e) (grid e) = LinearQFT.parallel (fun i => run (gs i)) := by
  obtain ⟨_,⟨L,rfl,_,hl,hd⟩,he⟩ := slice_correct e gs h univ
  exact ⟨L,hl,hd,by simpa only [segment,mem_univ,if_true] using he⟩

end HexagonV2.Schedule
