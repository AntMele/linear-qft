import LinearQFT.Assembly.Round
import LinearQFT.Circuit.Delivery

/-!
The first half of a fresh batch is delivered to the consumer. Its
second half becomes two sets of checks. This partition is a change
of view, so all positions remain where the batch was prepared.
-/

namespace LinearQFT.Assembly
open Circuit Factory Resource

def concatenate (j : ℕ) (x y : Row) : Row :=
  fun i => if i < j then x i else y (i-j)

def tail (x : Row) : Row := fun i => x (i+1)

def batchRow (h : ℕ) (x y z : Row) : Row :=
  concatenate (2*h) x (concatenate h y z)

theorem split_view (p m j k : ℕ) (e : m = j+k) (x y : Row) :
    View (splitAt p m j k e) (group (concatenate j x y) p m)
      (pair (group x p j) (group y p k)) := by
  rintro (⟨i,r⟩|⟨i,r⟩)
  · refine ⟨((finCongr e).symm (finSumFinEquiv (Sum.inl i)),r),?_,fun _ => rfl⟩
    change cell (x i.val) p r = cell (concatenate j x y i.val) p r
    simp [concatenate]
  · refine ⟨((finCongr e).symm (finSumFinEquiv (Sum.inr i)),r),?_,fun _ => rfl⟩
    change cell (y i.val) p r = cell (concatenate j x y (j+i.val)) p r
    simp [concatenate]

theorem batch_view (p h : ℕ) (x y z : Row) :
    View (splitBatch p h) (group (batchRow h x y z) p (4*h))
      (pair (group x p (2*h)) (checks y z p h)) :=
  (split_view _ _ _ _ _ _ _).trans ((View.refl _).prod (split_view _ _ _ _ _ _ _))

theorem pop_view (p k : ℕ) (x : Row) :
    View (splitFirst p k) (group x p (k+1)) (pair (cell (x 0) p) (group (tail x) p k)) :=
  View.cons _

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {S : Set Wire}

theorem pop_correct (input : Frame A) (p k : ℕ) (x : Row) :
    Realizes S S (pair input (group x p (k+1)))
      (pair (pair input (cell (x 0) p)) (group (tail x) p k))
      (Slot.pop A p k) (fixed []) :=
  ((Realizes.layout (pop_view p k x)).right input).skip (Realizes.layout (View.assoc _ _ _).symm)

set_option synthInstance.maxSize 512 in
theorem unpack_correct (input : Frame A) (p h : ℕ) (x y z : Row) :
    Realizes S S (pair input (group (batchRow h x y z) p (4*h)))
      (pair (pair input (group x p (2*h))) (checks y z p h)) (unpack A p h) (fixed []) :=
  ((Realizes.layout (batch_view p h x y z)).right input).skip
    (Realizes.layout (View.assoc _ _ _).symm)

end LinearQFT.Assembly
