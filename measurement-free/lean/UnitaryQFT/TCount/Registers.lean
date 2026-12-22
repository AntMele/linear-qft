import UnitaryQFT.TCount.Parallel
import LinearQFT.Circuit.Layout

/-! The wire and register conventions of the unitary upper bound. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

open LinearQFT.Circuit

variable {A B C I J K L : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]
  [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {F : Frame A J} {G : Frame B K} {k : ℕ} {M : Op A B}

theorem Run.rename {U : Frame A I} {V : Frame B L} (h : Run F G k M)
    (hu : ∀ j, ∃ i, F.op j = U.op i) (hv : ∀ l, ∃ j, V.op l = G.op j) :
    Run U V k M := by
  have ha : U.Clifford F 1 := by
    intro j; obtain ⟨i,hi⟩ := hu j
    exact Or.inr ⟨i,Or.inl (by simp [hi])⟩
  have hb : G.Clifford V 1 := by
    intro l; obtain ⟨j,hj⟩ := hv l
    exact Or.inr ⟨j,Or.inl (by simp [hj])⟩
  simpa using ((Run.clifford ha).seq h).seq (Run.clifford hb)

theorem run_id (F : Frame A J) : Run F F 0 1 :=
  Run.clifford fun i => Or.inr ⟨i,Or.inl (by simp)⟩

abbrev regs (A : Type) [Reg A] [Fintype A] [DecidableEq A] :=
  strings (I:=Pos A) (Reg.enc (A:=A))

variable [Reg A] [Reg B] [Reg C]

@[simp] theorem reg_entry (x y : A) (j : Pos A → Axis) :
    (regs A).op j x y = ∏ i, sigma (j i) (atBit x i) (atBit y i) := rfl

theorem wiring {e : A ≃ B} (he : Wiring e) : Run (regs A) (regs B) 0 (perm e) := by
  obtain ⟨r,h⟩ := he.positions
  apply Run.clifford
  apply relabel
  intro j
  refine ⟨fun i => j (r.symm i),fun x y => ?_⟩
  rw [reg_entry,reg_entry,← Equiv.prod_comp r (fun i =>
    sigma (j (r.symm i)) (atBit x i) (atBit y i))]
  simp only [h,Equiv.symm_apply_apply]

theorem pair_regs (j : (Pos A → Axis) × (Pos B → Axis)) :
    ((regs A).pair (regs B)).op j = (regs (A × B)).op (Sum.elim j.1 j.2) := by
  rcases j with ⟨r,s⟩
  ext ⟨x,a⟩ ⟨y,b⟩
  rw [Frame.pair_apply,reg_entry,reg_entry,reg_entry]
  change _ = ∏ i : Pos A ⊕ Pos B, _
  rw [Fintype.prod_sum_type]
  simp only [at_inl,at_inr,Sum.elim_inl,Sum.elim_inr]

theorem unpair_regs (A B : Type) [Reg A] [Reg B] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (l : Pos (A × B) → Axis) :
    ∃ j, (regs (A × B)).op l = ((regs A).pair (regs B)).op j := by
  refine ⟨(fun i => l (.inl i),fun i => l (.inr i)),?_⟩
  rw [pair_regs]
  congr 1; funext i; cases i <;> rfl

theorem pair_frame (A B : Type) [Reg A] [Reg B] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (j : (Pos A → Axis) × (Pos B → Axis)) :
    ∃ i, ((regs A).pair (regs B)).op j = (regs (A × B)).op i :=
  ⟨_, pair_regs j⟩

theorem reg_bit (j : Pos Bool → Axis) : (regs Bool).op j = bitFrame.op (j ()) := by
  ext a b
  rw [reg_entry]
  change (∏ i : Unit, sigma (j i) a b) = _
  rw [Fintype.prod_unique]
  rfl

theorem single_bit (i : Axis) : ∃ j, bitFrame.op i = (regs Bool).op j :=
  ⟨fun _ => i, (reg_bit (fun _ => i)).symm⟩

theorem regs_lift (h : Run (regs A) (regs B) k M) (C : Type) [Reg C] [Fintype C]
    [DecidableEq C] :
    Run (regs (A × C)) (regs (B × C)) k (onLeft M C) :=
  (h.lift (regs C)).rename (pair_frame A C) (unpair_regs B C)

theorem adj_view {U : Sq A} (h : Run (regs A) (regs A) k U) {e : B ≃ A}
    (he : Wiring e) : Run (regs B) (regs B) k (U.submatrix e e) := by
  have he' : perm e.symm * (U * perm e) = U.submatrix e e := by
    ext x y
    rw [perm_mul]
    simp [Matrix.mul_apply,perm]
  simpa only [he',zero_add,add_zero] using ((wiring he).seq h).seq (wiring he.symm)
