import HexagonV2.Physical.Uncompute

/-!
# Loading fixed bits in parallel
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

omit [Fintype A] in
theorem Moves.const (a : A) :
    Moves (fun x : A => xorSubset univ x a) (width A*9) 9 := by
  let f := fun i : Pos A => fun b : Bool => b ^^ atBit a i
  have hf (i : Pos A) : Moves (f i) 9 9 := by
    unfold f
    cases atBit a i
    · simpa using (Moves.same Bool).mono (by decide : 0 ≤ 9) (by decide : 0 ≤ 9)
    · simpa using (show Moves (fun b => !b) 9 9 from Moves.atom Reversible.x)
  apply ((Moves.rows hf).view (bits_layout A)).change
  intro x
  apply bit_ext
  intro i
  simp [atBit,xorSubset,f]

omit [Fintype B] in
theorem Computes.const (A : Type) [Reg A] [DecidableEq A] (b : B) :
    Computes (fun _ : A => b) (width B*9) 9 :=
  .direct ((Moves.const b).right A) (by omega) (fun _ => Prod.ext rfl (xorSubset_zero _))

end HexagonV2.Physical
