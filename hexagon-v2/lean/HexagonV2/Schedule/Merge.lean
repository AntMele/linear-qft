import HexagonV2.Schedule.Region

/-!
# Running disjoint lists in parallel

Merge the first layers, then the remaining ones. Moving one layer
past the other list preserves the physical matrix because their
wire sets are disjoint. The number of gates is unchanged.
-/

noncomputable section
namespace HexagonV2.Schedule
open LinearQFT Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing

variable {n m k d t : ℕ} {S T : Finset (Fin n)} {x y : List (Gate n)}

theorem nil_sched : Scheduled ([] : List (Gate n)) d :=
  serial [] (Nat.zero_le _)

theorem prepend {l : List (Gate n)} (h : Legal l) (hx : Scheduled x d) :
    Scheduled (l++x) (d+1) := by
  obtain ⟨xs,rfl,hl,hd⟩ := hx
  refine ⟨l::xs,rfl,?_,by simpa⟩
  simpa only [List.forall_mem_cons] using And.intro h hl

theorem uncons (h : Scheduled x (d+1)) :
    ∃ a b, x = a ++ b ∧ Legal a ∧ Scheduled b d := by
  obtain ⟨xs,rfl,hl,hd⟩ := h
  cases xs with
  | nil => exact ⟨[],[],rfl,List.Pairwise.nil,nil_sched⟩
  | cons a xs =>
    simp only [List.forall_mem_cons] at hl
    exact ⟨a,xs.flatten,rfl,hl.1,xs,rfl,hl.2,by simpa using hd⟩

theorem merge (hx : Uses S x) (hy : Uses T y) (ht : Disjoint S T)
    (dx : Scheduled x d) (dy : Scheduled y d) :
    ∃ z, Uses (S ∪ T) z ∧ Scheduled z d ∧ z.length = x.length+y.length ∧
      run z = run y * run x := by
  induction d generalizing x y with
  | zero =>
    obtain ⟨xs,rfl,_,hxs⟩ := dx
    obtain ⟨ys,rfl,_,hys⟩ := dy
    simp at hxs hys
    subst xs ys
    exact ⟨[],uses_nil _,nil_sched,rfl,by simp [run]⟩
  | succ d ih =>
    obtain ⟨a,x,rfl,ha,dx⟩ := uncons dx
    obtain ⟨b,y,rfl,hb,dy⟩ := uncons dy
    obtain ⟨h₁,h₂⟩ := uses_append.mp hx
    obtain ⟨h₃,h₄⟩ := uses_append.mp hy
    obtain ⟨z,hz,dz,nz,rz⟩ := ih h₂ h₄ dx dy
    refine ⟨(a++b)++z,uses_append.mpr ⟨uses_append.mpr ⟨h₁.mono subset_union_left,
      h₃.mono subset_union_right⟩,hz⟩,prepend (legal_merge h₁ h₃ ht ha hb) dz,?_,?_⟩
    · simp only [List.length_append]; omega
    · simp only [run_append,rz,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (run x) (run b),h₂.commute h₃ ht,Matrix.mul_assoc]

theorem then_do {e : ℕ} (a : Scheduled x d) (b : Scheduled y e) :
    Scheduled (x ++ y) (d+e) := by
  obtain ⟨xs,rfl,hl,hx⟩ := a
  obtain ⟨ys,rfl,hr,hy⟩ := b
  refine ⟨xs ++ ys,by simp,?_,by simpa using Nat.add_le_add hx hy⟩
  intro l h
  exact (List.mem_append.mp h).elim (hl l) (hr l)

end HexagonV2.Schedule
