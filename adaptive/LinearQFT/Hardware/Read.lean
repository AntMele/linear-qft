import LinearQFT.Hardware.Alphabet
import LinearQFT.Stream.Lift

/-! A destructive computational measurement is a list of addressed single-bit reads. -/

noncomputable section
namespace LinearQFT.Hardware
open Circuit Assembly Compiler Matrix

variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  {S : Set Wire} {x : Frame A} {y : Frame B}

theorem reset (x : Frame A) (hy : Owned S y) :
    Exec S (S \ Set.range y) x (pair x y) (Process.single (zeroIn A B))
      (fun _ => clear y (order B)) :=
  (Exec.reset (x := x) (free hy) (lists B)).start (Set.diff_union_of_subset hy.2)

theorem read (S : Set Wire) (x : Frame A) (y : Frame B) :
    Exec S (S ∪ Set.range y) (pair x y) x (readRight A B) (observe (A := B) y (order B)) := by
  have h := Exec.read (S := S) (x := x) (observe_correct y (lists B))
  refine h.rename (G := readRight A B) (Equiv.refl B) ?_
  intro i
  change _ = (readRight A B).K i * onRight A (1 : Sq B)
  rw [onRight_one,Matrix.mul_one]

omit [Reg A] in
theorem measured_basis (V : Sq B) (i : B) :
    (measureRight A V).K i * zeroIn A B = V i (zeros B) • (1 : Sq A) := by
  change (readRight A B).K i * onRight A V * zeroIn A B = _
  rw [Matrix.mul_assoc,zero_move]
  ext u v
  rw [readRight_mul,move_col,onRight_apply,Matrix.smul_apply,Matrix.one_apply]
  cases eq_or_ne u v <;> simp_all

end LinearQFT.Hardware
