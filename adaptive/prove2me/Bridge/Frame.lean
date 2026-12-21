import Bridge.Paths
import LinearQFT.Circuit.Register

/-! A frame places the live bits on distinct wires. Every other wire is zero. -/
noncomputable section
namespace LinearQFT.Bridge
open Circuit Matrix QAlgorithms

abbrev Place (w : ℕ) (A : Type) [Reg A] := Pos A ↪ Fin w
variable {w : ℕ} {A B D R : Type} [Reg A] [Reg B] [Reg R]

def loc (x : Place w A) (a : A) (i : Fin w) : Bool :=
  decide (∃ j, x j = i ∧ atBit a j = true)

@[simp] theorem loc_on (x : Place w A) (a : A) (j : Pos A) :
    loc x a (x j) = atBit a j := by simp [loc,x.injective.eq_iff]

theorem loc_off {x : Place w A} {i : Fin w} (a : A) (h : i ∉ Set.range x) :
    loc x a i = false := by
  simp only [loc,decide_eq_false_iff_not]
  exact fun ⟨j,hj,_⟩ => h ⟨j,hj⟩

def col (z : D → Qubits w) : Col D w := Matrix.of fun y d => if y = z d then 1 else 0
def enc (x : Place w A) : Col A w := col (loc x)

@[simp] theorem mul_col {E : Type} (M : Matrix E (Qubits w) ℂ) (z : D → Qubits w)
    (u : E) (i : D) : (M * col z) u i = M u (z i) := by
  simp [col,Matrix.mul_apply, mul_ite]

theorem loc_eq {x : Place w A} {a : A} {z : Qubits w}
    (hi : ∀ j, z (x j) = atBit a j)
    (ho : ∀ i, i ∉ Set.range x → z i = false) : z = loc x a := by
  funext i
  by_cases h : i ∈ Set.range x
  · obtain ⟨j,rfl⟩ := h
    rw [loc_on,hi]
  · rw [ho i h,loc_off _ h]

def fst (x : Place w (A × B)) : Place w A :=
  ⟨fun i => x (Sum.inl i), fun _ _ h => Sum.inl.inj (x.injective h)⟩

def snd (x : Place w (A × B)) : Place w B :=
  ⟨fun i => x (Sum.inr i), fun _ _ h => Sum.inr.inj (x.injective h)⟩

theorem enlarge (x : Place w A) (B : Type) [Reg B] (h : width A + width B ≤ w) :
    ∃ y : Place w (A × B), fst y = x := by
  classical
  have hc : Fintype.card (Pos B) ≤ Fintype.card ((Set.range x)ᶜ : Set (Fin w)) := by
    rw [Fintype.card_compl_set,Fintype.card_congr (Equiv.ofInjective x x.injective).symm,Fintype.card_fin]
    unfold width at h
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨⟨Sum.elim x (fun j => (f j).val),?_⟩,rfl⟩
  rintro (i|i) (j|j) he
  · exact congrArg Sum.inl (x.injective he)
  · exact ((f j).property ⟨i,he⟩).elim
  · exact ((f i).property ⟨j,he.symm⟩).elim
  · exact congrArg Sum.inr (f.injective (Subtype.ext he))

@[simp] theorem loc_zero (x : Place w (A × B)) (a : A) :
    loc x (a,zeros B) = loc (fst x) a := by
  apply loc_eq
  · intro j
    change loc x _ (x (Sum.inl j)) = _
    simp
  intro i hi
  by_cases hx : i ∈ Set.range x
  · obtain ⟨j,rfl⟩ := hx
    cases j with
    | inl j => exact (hi ⟨j,rfl⟩).elim
    | inr j => simp
  exact loc_off _ hx

theorem relabel_left {e : A ≃ B} (he : Wiring e) (x : Place w (A × R)) :
    ∃ y : Place w (B × R), snd y = snd x ∧ ∀ a r, loc y (e a,r) = loc x (a,r) := by
  obtain ⟨r,hr⟩ := he.positions
  let s := Equiv.sumCongr r (Equiv.refl (Pos R))
  let y := s.toEmbedding.trans x
  refine ⟨y,rfl,fun a z => ?_⟩
  symm
  apply loc_eq
  · intro i
    change loc x (a,z) (x (s i)) = _
    rw [loc_on]
    cases i with
    | inl j => exact (hr a j).symm
    | inr j => rfl
  · intro i hi
    apply loc_off
    rintro ⟨j,rfl⟩
    exact hi ⟨s.symm j,congrArg x (s.apply_symm_apply j)⟩

end LinearQFT.Bridge
