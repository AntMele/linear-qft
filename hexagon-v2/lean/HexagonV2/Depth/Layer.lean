import HexagonV2.Depth.Model

/-!
# One layer of a backwards light cone

The selected sublist has precisely the same action on the tested
observable. Every retained gate meets a distinct original test wire.
Only two-qubit gates can enlarge the support.
-/
noncomputable section
namespace HexagonV2.Model
open Matrix Finset UnitaryQFT.Precision
open LinearQFT (Sq)

variable {ι : Type} {w : ℕ} (M : Model ι w) {S T : Finset (Fin w)}
  {O : Sq (Bits w)} {l : List ι}

def pull (l : List ι) (O : Sq (Bits w)) := (M.eval l)ᴴ * O * M.eval l

@[simp] theorem pull_nil : M.pull [] O = O := by simp [pull,eval]

theorem pull_cons (i : ι) : M.pull (i::l) O = (M.mat i)ᴴ * M.pull l O * M.mat i := by
  simp only [pull,eval,conjTranspose_mul,Matrix.mul_assoc]

theorem pull_append (l k : List ι) (O : Sq (Bits w)) :
    M.pull (l ++ k) O = M.pull l (M.pull k O) := by
  simp only [pull,eval_append,conjTranspose_mul,Matrix.mul_assoc]

theorem skip (i : ι) (h : Supported T O) (hd : Disjoint T (M.wires i)) :
    (M.mat i)ᴴ * O * M.mat i = O := by
  rw [Matrix.mul_assoc,(h.commute (M.locality i) hd).eq,← Matrix.mul_assoc,
    (M.iso i).gram,Matrix.one_mul]

theorem include_gate (i : ι) (h : ¬Disjoint T (M.wires i)) :
    (T ∪ M.wires i).card ≤ T.card + M.pairCost i := by
  obtain ⟨j,hj,hj'⟩ := Finset.not_disjoint_iff.mp h
  have hp := card_pos.mpr (show (T ∩ M.wires i).Nonempty from ⟨j,mem_inter.mpr ⟨hj,hj'⟩⟩)
  have := card_union_add_card_inter T (M.wires i)
  unfold pairCost; omega

/-- Count a charge on a wire not yet charged to the tail of this layer. -/
private theorem charge {i : ι} (h : ¬Disjoint T (M.wires i)) (ht : T ⊆ S ∪ M.area l)
    (hd : Disjoint (M.wires i) (M.area l)) :
    (S ∩ M.area l).card < (S ∩ M.area (i::l)).card := by
  obtain ⟨j,hj,hj'⟩ := Finset.not_disjoint_iff.mp h
  have he := Finset.disjoint_left.mp hd hj'
  have hs := (mem_union.mp (ht hj)).resolve_right he
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨h₁,mem_union.mpr (.inr h₂)⟩
  · intro h'
    exact he (mem_inter.mp (h' (mem_inter.mpr ⟨hs,mem_union.mpr (.inl hj')⟩))).2

theorem one_layer (hl : M.layer l) (S : Finset (Fin w)) :
    ∃ (T : Finset (Fin w)) (k : List ι),
      T ⊆ S ∪ M.area l ∧
      k.length ≤ (S ∩ M.area l).card ∧
      T.card ≤ S.card + k.length ∧
      T.card ≤ S.card + M.pairs l ∧
      ∀ O, Supported S O → Supported T (M.pull l O) ∧ M.pull l O = M.pull k O := by
  induction l with
  | nil => exact ⟨S,[],subset_union_left,by simp,by simp,by simp [pairs],fun _ ho => ⟨by simpa, rfl⟩⟩
  | cons i l ih =>
    obtain ⟨hd,hL⟩ := (M.layer_cons i l).mp hl
    obtain ⟨T,k,ht,hk,htk,htp,acting⟩ := ih hL
    have hh : T ⊆ S ∪ M.area (i::l) := by
      exact ht.trans (union_subset_union_right subset_union_right)
    have hcost : M.pairs (i::l) = M.pairCost i + M.pairs l := by simp [pairs]
    by_cases h : Disjoint T (M.wires i)
    · refine ⟨T,k,hh,hk.trans (card_le_card (inter_subset_inter (Subset.refl _) subset_union_right)),
        htk,by omega,?_⟩
      intro O ho
      obtain ⟨hs,eq⟩ := acting O ho
      rw [pull_cons,M.skip i hs h]
      exact ⟨hs,eq⟩
    · have hm := M.include_gate i h
      have ha := M.pair_le i
      have hc := M.charge h ht hd
      refine ⟨T ∪ M.wires i,i::k,union_subset hh ?_,?_,?_,?_,?_⟩
      · exact subset_union_left.trans subset_union_right
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
      · omega
      · intro O ho
        obtain ⟨hs,eq⟩ := acting O ho
        rw [pull_cons,pull_cons]
        exact ⟨hs.sandwich (M.locality i),by rw [eq]⟩

end HexagonV2.Model
