import HexagonV2.Schedule.Merge

/-!
# Physical bounds for a matrix

A witness records a gate list, the wires it may use, a bound on its
length and a legal schedule. Sequential composition adds both bounds.
For disjoint subcircuits the depths need only be bounded by a common d.
-/

noncomputable section
namespace HexagonV2.Schedule
open LinearQFT Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing

variable {n m k d t : ℕ} {S T : Finset (Fin n)} {x y : List (Gate n)}



def Placed (S : Finset (Fin n)) (U : Sq (Precision.Bits n)) (k d : ℕ) :=
  ∃ x, run x = U ∧ Uses S x ∧ x.length ≤ k ∧ Scheduled x d

variable {U V : Sq (Precision.Bits n)}

theorem Placed.idle (S : Finset (Fin n)) (k d : ℕ) :
    Placed S 1 k d := ⟨[],rfl,uses_nil _,Nat.zero_le _,nil_sched⟩

theorem Placed.mono (h : Placed S U k d) (hs : S ⊆ T) (hk : k ≤ m) (hd : d ≤ t) :
    Placed T U m t := by
  obtain ⟨x,he,hx,hl,ls,hf,ha,hb⟩ := h
  exact ⟨x,he,hx.mono hs,hl.trans hk,ls,hf,ha,hb.trans hd⟩

theorem Placed.seq (h : Placed S U k d) (h' : Placed S V m t) :
    Placed S (V*U) (k+m) (d+t) := by
  obtain ⟨x,rfl,hx,hl,hd⟩ := h
  obtain ⟨y,rfl,hy,hr,ht⟩ := h'
  exact ⟨x++y,run_append _ _,uses_append.mpr ⟨hx,hy⟩,
    by simpa using Nat.add_le_add hl hr,then_do hd ht⟩

theorem Placed.beside (h : Placed S U k d) (h' : Placed T V m d) (hst : Disjoint S T) :
    Placed (S ∪ T) (V*U) (k+m) d := by
  obtain ⟨x,rfl,hx,hl,hd⟩ := h
  obtain ⟨y,rfl,hy,hr,ht⟩ := h'
  obtain ⟨z,hz,dz,nz,rz⟩ := merge hx hy hst hd ht
  exact ⟨z,rz,hz,nz.trans_le (Nat.add_le_add hl hr),dz⟩

theorem resite (e : Fin m ↪ Fin n) {gs : List (Gate m)} (h : Scheduled gs d) :
    Scheduled (gs.map (Gate.relocate e)) d := by
  obtain ⟨ls,rfl,hl,hd⟩ := h
  refine ⟨ls.map (List.map (Gate.relocate e)),by simp,?_,by simpa⟩
  intro l ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  apply List.pairwise_map.mpr
  apply (hl a ha).imp
  intro u v huv
  rw [touches_relocate,touches_relocate]
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨j,hj',rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨k,hk,h⟩ := Finset.mem_map.mp hj
  exact Finset.disjoint_left.mp huv hj' (e.injective h ▸ hk)

theorem place (e : Fin m ↪ Fin n) {gs : List (Gate m)} (h : Scheduled gs d) :
    Placed (univ.map e) (run (gs.map (Gate.relocate e))) gs.length d :=
  ⟨_,rfl,uses_relocate _ _,by simp,resite e h⟩

end HexagonV2.Schedule
