import HexagonV2.Physical.Moves

/-!
# Copying a whole register in one layer
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}
variable {I : Type} [Fintype I] [DecidableEq I]

def splitRows (I A B : Type) : (I → A × B) ≃ (I → A) × (I → B) where
  toFun f := (fun i => (f i).1,fun i => (f i).2)
  invFun x i := (x.1 i,x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem split_layout (I A B : Type) [Fintype I] [DecidableEq I] [Reg A] [Reg B] :
    Wiring (splitRows I A B) := by
  rintro (⟨i,k⟩|⟨i,k⟩)
  · exact ⟨(i,Sum.inl k),fun _ => rfl⟩
  · exact ⟨(i,Sum.inr k),fun _ => rfl⟩

theorem bits_layout (A : Type) [Reg A] : Wiring (Reg.enc (A:=A)) :=
  fun i => ⟨i.1,fun _ => rfl⟩

def toggle (f : A → B) (x : A × B) : A × B := (x.1,xorSubset univ x.2 (f x.1))

omit [Reg A] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem toggle_zero (f : A → B) (x : A) : toggle f (x,zeros B) = (x,f x) :=
  Prod.ext rfl (xorSubset_zero _)

omit [Reg A] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem toggle_self (f : A → B) (x : A) : toggle f (x,f x) = (x,zeros B) :=
  Prod.ext rfl (xorSubset_again _)

theorem duplicate (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Moves (toggle (fun x : A => x)) (width A*9) 9 := by
  have hc : Moves (fun z : Bool × Bool => (z.1,z.2 ^^ z.1)) 9 9 := Moves.atom Reversible.cnot
  have hw := ((bits_layout A).prod (bits_layout A)).trans (split_layout (Pos A) Bool Bool).symm
  apply ((Moves.rows (I:=Pos A) (F:=fun _ => fun z : Bool × Bool => (z.1,z.2 ^^ z.1))
    (fun _ => hc)).view hw).change
  intro z
  apply Prod.ext
  · exact (Reg.enc (A:=A)).symm_apply_apply _
  · change Reg.enc.symm (fun i => atBit z.2 i ^^ atBit z.1 i) = xorSubset univ z.2 z.1
    simp [xorSubset]

end HexagonV2.Physical
