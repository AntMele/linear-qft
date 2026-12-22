import HexagonV2.Physical.Copy

/-!
# A partial matching between two sets of bit positions

Each requested output reads either zero or its own distinct source.
Complete that matching with unused wires, copy in parallel and restore
the extra wires to zero.
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}
def Pick (f : A → B) : Prop :=
  ∃ e : Pos B ↪ Pos (A × B), ∀ (x : A) (j : Pos B),
    atBit (f x) j = atBit (x,zeros B) (e j)

theorem extend_pos {I J : Type} [Fintype I] [Fintype J] (e r : I ↪ J) :
    ∃ π : Equiv.Perm J, ∀ i, π (e i) = r i := by
  classical
  let k := e.toEquivRange.symm.trans r.toEquivRange
  refine ⟨k.extendSubtype,fun i => ?_⟩
  rw [k.extendSubtype_apply_of_mem _ (Set.mem_range_self i)]
  simp [k]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem Pick.align {f : A → B} (h : Pick f) :
    ∃ e : (A × B) ≃ (A × B), Wiring e ∧ ∀ x, (e (x,zeros B)).2 = f x := by
  obtain ⟨r,hr⟩ := h
  let j : Pos B ↪ Pos (A × B) := ⟨Sum.inr,Sum.inr_injective⟩
  obtain ⟨π,hπ⟩ := extend_pos j r
  let e := (Reg.enc (A:=A × B)).trans
    ((Equiv.arrowCongr π.symm (Equiv.refl Bool)).trans Reg.enc.symm)
  have he (x : A × B) (k : Pos (A × B)) : atBit (e x) k = atBit x (π k) := by
    simp [e,atBit]
  refine ⟨e,fun k => ⟨π k,fun x => he _ _⟩,?_⟩
  intro x
  apply bit_ext
  intro k
  change atBit (e (x,zeros B)) (j k) = _
  rw [he,hπ,hr]

theorem Pick.moves {f : A → B} (h : Pick f) :
    Moves (toggle f) (width B*9+width B) 9 := by
  obtain ⟨e,he,hf⟩ := h.align
  have hw := ((Wiring.swapLast A B B).trans (he.prod (Wiring.refl B))).trans
    (Wiring.assoc A B B)
  apply (((duplicate B).right A).view hw).clean
  rintro ⟨x,y⟩
  change (((e.symm (e (x,zeros B))).1,xorSubset univ y (e (x,zeros B)).2),
    (e.symm (e (x,zeros B))).2) = _
  rw [e.symm_apply_apply,hf]
  rfl

end HexagonV2.Physical
