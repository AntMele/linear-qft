import UnitaryQFT.Classical.GateAtoms

/-! Indexed gate lists for the H, T, CNOT alphabet. Allocate the same
pool of scratch wires to both factors of a product. In a clean call, the
extra register uses the end of the pool and is returned in the zero state. -/
noncomputable section
namespace UnitaryQFT.Preprocessing
open LinearQFT LinearQFT.Circuit Matrix

namespace Assembly
variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {g a : ℕ} {U : Sq A}

def Compiled (U : Sq A) (g a : ℕ) : Prop :=
  ∀ {n : ℕ} (p : Layout A n a), ∃ l : List (Gate n), l.length ≤ g ∧
    ∀ x, Holds p x → run l * move x = move x * U

omit [DecidableEq A] in
theorem Compiled.left (hu : Compiled U g a) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    Compiled (onLeft U B) g a := by
  intro n p
  obtain ⟨l,hl,he⟩ := hu p.left
  refine ⟨l,hl,?_⟩
  intro x hx
  ext z ⟨i,y⟩
  have h := congrArg (fun M => M z i) (he _ (hx.left y))
  simpa only [move_col, Matrix.mul_apply,Fintype.sum_prod_type,onLeft_apply,
    mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] using h

omit [DecidableEq A] [DecidableEq B] in
theorem Compiled.view (hu : Compiled U g a) {e : B ≃ A} (he : Wiring e) :
    Compiled (U.submatrix e e) g a := by
  intro n p
  obtain ⟨r,hr⟩ := he.positions
  obtain ⟨l,hl,hm⟩ := hu (p.rename r)
  refine ⟨l,hl,?_⟩
  intro x hx
  ext z y
  have h := congrArg (fun M => M z (e y)) (hm _ (hx.rename e r hr))
  rw [move_col, Matrix.mul_apply, ← Equiv.sum_comp e.symm]
  dsimp only at h
  rw [move_col,e.symm_apply_apply,Matrix.mul_apply] at h
  simpa only [e.apply_symm_apply,submatrix_apply,move,Matrix.of_apply] using h

theorem Compiled.clean {V : Sq (A × B)} (hv : Compiled V g a)
    (restored : V * zeroIn A B = zeroIn A B * U) :
    Compiled U (g + width B) (a + width B) := by
  intro n p
  obtain ⟨l,hl,he⟩ := hv p.extend
  refine ⟨l,hl.trans (Nat.le_add_right _ _),?_⟩
  intro x hx
  have h : move (extendData p x) * zeroIn A B = move x := by
    rw [zero_move,move_mul]
    exact congrArg move (funext hx.reset)
  calc
    _ = run l * (move (extendData p x) * zeroIn A B) := by rw [h]
    _ = move x * U := by
      rw [←Matrix.mul_assoc,he _ hx.extend,Matrix.mul_assoc,restored,←Matrix.mul_assoc,h]

theorem compile (hu : Alphabet U g a) : Compiled U g a := by
  induction hu with
  | skip =>
    exact fun p => ⟨[],le_rfl,fun x _ => by simp [run]⟩
  | had =>
    intro n p
    exact ⟨[.H (p.data ())],le_rfl,fun x hx => by rw [run_single,on_H hx]⟩
  | piOverFour =>
    intro n p
    exact ⟨[.T (p.data ())],le_rfl,fun x hx => by rw [run_single,on_T hx]⟩
  | cnot =>
    intro n p
    have h : p.data (.inl ()) ≠ p.data (.inr ()) := fun h => by cases p.one h
    exact ⟨[.CNOT _ _ h],le_rfl,fun x hx => by rw [run_single,on_CNOT hx]⟩
  | mul _ _ hv hu =>
    intro n p
    obtain ⟨r,hr,he⟩ := hv (p.take (le_max_left _ _))
    obtain ⟨l,hl,hf⟩ := hu (p.take (le_max_right _ _))
    refine ⟨l ++ r,by rw [List.length_append, Nat.add_comm]; exact Nat.add_le_add hr hl,?_⟩
    intro x hx
    rw [run_append,Matrix.mul_assoc,hf _ (hx.take _),←Matrix.mul_assoc,
      he _ (hx.take _),Matrix.mul_assoc]
  | left _ _ ih => exact ih.left _
  | view _ h ih => exact ih.view h
  | clean _ h ih => exact ih.clean h
  | mono _ hg ha ih =>
    intro n p
    obtain ⟨l,hl,he⟩ := ih (p.take ha)
    exact ⟨l,hl.trans hg,fun x hx => he _ (hx.take ha)⟩

end Assembly

end UnitaryQFT.Preprocessing
