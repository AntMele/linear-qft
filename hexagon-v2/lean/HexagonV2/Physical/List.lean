import HexagonV2.Physical.Views

/-!
# From blocks to lists and back

A printed list on a canonical register layout can be moved to any
placement, with the same depth. We also obtain every constant-size
gate template from the existing Clifford and T compiler.
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

open UnitaryQFT.Preprocessing.Listing

omit [Fintype A] [DecidableEq A] in
theorem Builds.list (h : Builds U g d) (e : Pos A ≃ Fin n) :
    ∃ (a : ℕ) (l : List (Gate (n+a))), a ≤ g ∧ l.length ≤ g ∧ Scheduled l d ∧
      (run l).submatrix (config e a) (config e a) = U := by
  obtain ⟨c,hu,hc,h⟩ := h
  obtain ⟨l,hl,_,hg,hd⟩ := h (initial e c.aux)
  exact ⟨c.aux,l,hc,hg,hd,by rw [hl]; exact hu.compile e⟩

omit [Fintype A] [DecidableEq A] in
theorem from_list (e : Pos A ≃ Fin n) {l : List (Gate (n+a))} (ha : a ≤ g)
    (hl : l.length ≤ g) (hd : Scheduled l d) :
    Builds ((run l).submatrix (config e a) (config e a)) g d := by
  refine ⟨_,literal_has e l,ha,?_⟩
  intro N p
  refine (place (embed e p) hd).mono ?_ hl le_rfl
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  exact in_region.mpr fun h => outside_embed e p _ h j rfl

theorem atoms (h : Gates 3 U g a) : Builds U (9*g+a) (9*g) := by
  let e := Assembly.pos A
  obtain ⟨l,hl,hk⟩ := gate_list_with e (Alphabet.of_gates h)
  have he : (run l).submatrix (config e a) (config e a) = U := by
    ext x y
    exact exact_entry (Amplifier.exact_iff.mpr hk) (initial_holds e a).injective _ _
  rw [← he]
  exact from_list e (Nat.le_add_left _ _) (hl.trans (Nat.le_add_right _ _)) (serial l hl)

end HexagonV2.Physical
