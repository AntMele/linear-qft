import LinearQFT.Hardware.Place
import LinearQFT.Hardware.Swap

/-! Moving an arbitrary state to an empty frame preserves its channel. The old qubits read as zero. -/

noncomputable section
namespace LinearQFT.Hardware
open Circuit Assembly Compiler Matrix

open Circuit.Program
variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {S : Set Wire} {x y : Frame A}

def migrate (A : Type) [Reg A] [Fintype A] [DecidableEq A] : Process A A :=
  Circuit.Program.before (perm (Equiv.prodComm A A) * zeroIn A A) (readLeft A A)

theorem migrate_id (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    (migrate A).Exact 1 := by
  let c : A → ℂ := fun i => if i = zeros A then 1 else 0
  refine ⟨c,?_,?_⟩
  · intro i
    change (readLeft A A).K i * (perm (Equiv.prodComm A A) * zeroIn A A) = c i • (1 : Sq A)
    rw [← move_perm,zero_move,move_mul]
    ext a b
    rw [readLeft_mul]
    simp [move,c,Matrix.one_apply]
    split_ifs <;> simp_all
  · change (∑ i : A, ‖c i‖ ^ 2) = 1
    rw [Finset.sum_eq_single (zeros A)]
    · simp [c]
    · intro i _ hi; simp [c,hi]
    · simp

def migrateTape (x y : Frame A) (i : A) :=
  (clear y (order A) ++ swaps x y (order A)) ++ observe x (order A) i

omit [Fintype A] [DecidableEq A] in
theorem migrate_cost (x y : Frame A) (i : A) :
    Cost (migrateTape x y i) (5*width A) :=
  (((Cost.clears y).append (swaps_cost x y)).append (Cost.observes x i)).mono (by omega)

theorem move_to (x : Frame A) (hy : Owned S y) :
    Exec S ((S \ Set.range y) ∪ Set.range x) x y (migrate A) (migrateTape (A := A) x y) :=
  ((reset x hy).single_mul (.coherent (swap_frames x y))).pre (Exec.discard_left (lists A))

def route (A : Type) [Reg A] [Fintype A] [DecidableEq A] := (migrate A).seq (migrate A)

theorem route_id (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    (route A).Exact 1 := by
  simpa only [route,Matrix.one_mul] using (migrate_id A).seq (migrate_id A)

end LinearQFT.Hardware
