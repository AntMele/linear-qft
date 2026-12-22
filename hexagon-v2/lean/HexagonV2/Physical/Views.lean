import HexagonV2.Physical.Program

/-!
# Layout changes and clean subregisters

Only bit permutations can serve as free changes of coordinates.
Hiding a register pays for each of its wires.
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem Builds.view (h : Builds U g d) {e : B ≃ A} (he : Wiring e) :
    Builds (U.submatrix e e) g d := by
  obtain ⟨c,hu,hc,h⟩ := h
  obtain ⟨r,hr⟩ := he.positions
  refine ⟨_,hu.view e r hr,hc,?_⟩
  intro N p
  exact (h (p.rename r)).mono
    (subset (q:=p) (fun _ hk => ⟨fun i => hk.1 (r i),hk.2⟩)) le_rfl le_rfl

omit [Fintype A] [DecidableEq A] in
theorem Builds.left (h : Builds U g d) (B : Type) [Reg B] [DecidableEq B] :
    Builds (onLeft U B) g d := by
  obtain ⟨c,hu,hc,h⟩ := h
  refine ⟨_,hu.left B,hc,?_⟩
  intro N p
  exact (h p.left).mono (subset (q:=p)
    (fun _ hk => ⟨fun i => hk.1 (Sum.inl i),hk.2⟩)) le_rfl le_rfl

omit [Fintype A] [DecidableEq A] in
theorem Builds.right (h : Builds U g d) (B : Type) [Reg B] [DecidableEq B] :
    Builds (onRight B U) g d := (h.left B).view (Wiring.comm _ _)

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem Builds.hide {W : Sq (A × B)} (h : Builds W g d) :
    Builds (W.submatrix (fun i => (i,zeros B)) (fun i => (i,zeros B))) (g+width B) d := by
  obtain ⟨c,hu,hc,h⟩ := h
  let e := Assembly.pos B
  refine ⟨_,hu.hide e,Nat.add_le_add_right hc _,?_⟩
  intro N p
  refine (h (Wired.extend e p)).mono (subset (q:=p) ?_) (Nat.le_add_right _ _) le_rfl
  intro k hk
  refine ⟨?_,fun _ => hk.2 _⟩
  rintro (i|i)
  · exact hk.1 i
  · exact hk.2 _

theorem Builds.clean {W : Sq (A × B)} (h : Builds W g d)
    (he : W * zeroIn A B = zeroIn A B * U) : Builds U (g+width B) d := by
  have hh : W.submatrix (fun i => (i,zeros B)) (fun i => (i,zeros B)) = U := by
    ext x y
    have hh := congrArg (fun M => M (x,zeros B) y) he
    change (W * init A (zeros B)) (x,zeros B) y = (init A (zeros B) * U) (x,zeros B) y at hh
    simpa [mul_init,init_mul] using hh
  rw [← hh]
  exact h.hide

end HexagonV2.Physical
