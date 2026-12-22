import HexagonV2.Physical.Parallel

/-!
# Independent subroutines including private scratch space

Run each subroutine on a disjoint data row and put all their private
work registers in disjoint regions. Even for a nonunitary zero block,
the block of the combined list is the tensor product.
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

variable {I : Type} [Fintype I] [DecidableEq I]

theorem Builds.fin (U : Fin n → Sq A) (h : ∀ i, Builds (U i) g d) :
    Builds (LinearQFT.parallel U) (n*g) d := by
  induction n with
  | zero =>
    rw [show U = (fun _ => 1) from funext (fun i => Fin.elim0 i),parallel_one,zero_mul]
    exact (identity _).mono le_rfl (Nat.zero_le _)
  | succ n ih =>
    let V := fun i : Fin n => U i.succ
    have hh := ((h 0).tensor (ih V (fun i => h i.succ))).view (Wiring.cons A n)
    rw [Nat.succ_mul,Nat.add_comm (n*g) g]
    convert hh using 1
    ext x y
    change (∏ i, U i (x i) (y i)) = U 0 (x 0) (y 0) * ∏ i : Fin n, V i (x i.succ) (y i.succ)
    exact Fin.prod_univ_succ _

def turnRows (e : I ≃ Fin n) (A : Type) : (I → A) ≃ (Fin n → A) :=
  Equiv.arrowCongr e (Equiv.refl A)

theorem turn_layout (e : I ≃ Fin n) (A : Type) [Reg A] :
    Wiring (turnRows e A) := by
  rintro ⟨i,k⟩
  exact ⟨(e.symm i,k),fun _ => rfl⟩

theorem Builds.rows (U : I → Sq A) (h : ∀ i, Builds (U i) g d) :
    Builds (LinearQFT.parallel U) (Fintype.card I*g) d := by
  let e := Fintype.equivFin I
  have hh := (Builds.fin (fun j => U (e.symm j)) (fun j => h (e.symm j))).view (turn_layout e A)
  convert hh using 1
  ext x y
  exact (Fintype.prod_equiv e.symm (fun j => U (e.symm j) (x (e.symm j)) (y (e.symm j)))
    (fun i => U i (x i) (y i)) (fun _ => rfl)).symm

theorem Builds.copies (h : Builds U g d) (I : Type) [Fintype I] [DecidableEq I] :
    Builds (LinearQFT.parallel (fun _ : I => U)) (Fintype.card I*g) d :=
  Builds.rows _ (fun _ => h)

theorem word_hadamards (s : ℕ) : Builds (Shifts.wordHadamards s) (s*9) 9 := by
  have h : Builds hadamard 9 9 := atoms (Gates.H (P:=3))
  exact (Builds.fin (fun _ : Fin s => hadamard) (fun _ => h)).view (word_wire s)

end HexagonV2.Physical
