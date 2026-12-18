import LinearQFT.Stream.Consumer

/-! Lifting a consumer to one subregister of a larger data register. -/

noncomputable section
namespace LinearQFT
open Matrix Resource

variable {A B C D : Type} {p : ℕ}

theorem onRight_one [DecidableEq A] [DecidableEq B] :
    onRight A (1 : Sq B) = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j <;> simp [onRight_apply, Matrix.one_apply, h]

theorem onRight_mul [Fintype A] [DecidableEq A] [Fintype C]
    (V : Op C D) (U : Op B C) : onRight A (V * U) = onRight A V * onRight A U := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j <;> simp [Matrix.mul_apply, Fintype.sum_prod_type, onRight_apply, ite_mul, h]

namespace Slot
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [DecidableEq A] in
def coords (e : B ≃ A) (s : Slot p A) : Slot p B :=
  ⟨s.use.coords e (Equiv.prodCongr e (Equiv.refl _)), s.tp.coords _ _⟩

def right (B : Type) [Fintype B] [DecidableEq B] (s : Slot p A) : Slot p (B × A) :=
  ⟨(s.use.afterLeft B).coords (Equiv.refl _) (Equiv.prodAssoc B A (Pair p)),
    (s.tp.afterLeft _).coords _ _⟩

def left (B : Type) [Fintype B] [DecidableEq B] (s : Slot p A) : Slot p (A × B) :=
  (s.right B).coords (Equiv.prodComm _ _)

theorem supplied_entry (s : Slot p A) (v : Ket (Pair p)) (i : s.use.Outcome) (x y : A) :
    (s.supplied v).K i x y = ∑ r : Pair p, s.use.K i x (y,r) * v r := by
  change (s.use.K i * appendKet A v) x y = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [appendKet, mul_ite]

theorem supplied_coords (s : Slot p A) (e : B ≃ A) (v : Ket (Pair p)) :
    (s.coords e).supplied v = (s.supplied v).coords e e := by
  change Process.mk s.use.Outcome _ = Process.mk s.use.Outcome _
  congr 1
  funext i
  ext x y
  exact (supplied_entry (s.coords e) v i x y).trans (supplied_entry s v i (e x) (e y)).symm

theorem supplied_right (s : Slot p A) (v : Ket (Pair p)) :
    (s.right B).supplied v = (s.supplied v).afterLeft B := by
  change Process.mk s.use.Outcome _ = Process.mk s.use.Outcome _
  congr 1
  funext i
  ext ⟨x,a⟩ ⟨y,b⟩
  refine (supplied_entry (s.right B) v i (x,a) (y,b)).trans ?_
  change ∑ r : Pair p, onRight B (s.use.K i) (x,a) (y,b,r) * v r =
    onRight B ((s.supplied v).K i) (x,a) (y,b)
  by_cases hh : x = y <;> simp only [onRight_apply, hh, supplied_entry, ite_true, ite_false,
    zero_mul, Finset.sum_const_zero]

theorem supplied_left (s : Slot p A) (v : Ket (Pair p)) :
    (s.left B).supplied v = (s.supplied v).withRef B := by
  rw [left, supplied_coords, supplied_right]
  rfl

/-- A list of consumers with a separate exact implementation proof for
every slot. -/
inductive Implements : List (Slot p A) → Sq A → Prop
  | nil : Implements [] 1
  | cons {s : Slot p A} {l : List (Slot p A)} {U V : Sq A}
      (h : (s.supplied (choi p)).Exact U) (t : Implements l V) :
      Implements (s :: l) (V * U)

namespace Implements
variable {l : List (Slot p A)} {U : Sq A}

theorem exact (h : Implements l U) : (ideal l).Exact U := by
  induction h with
  | nil => exact Process.Exact.single _
  | cons h _ ih => exact h.seq ih

theorem coords (h : Implements l U) (e : B ≃ A) :
    Implements (l.map (Slot.coords e)) (U.submatrix e e) := by
  induction h with
  | nil =>
    rw [List.map_nil, Matrix.submatrix_one_equiv]
    exact .nil
  | @cons s t V W hs _ ih =>
    rw [List.map_cons, ← Matrix.submatrix_mul_equiv W V e e e]
    exact .cons (by rw [supplied_coords]; exact hs.coords e e) ih

theorem right (h : Implements l U) (B : Type) [Fintype B] [DecidableEq B] :
    Implements (l.map (Slot.right B)) (onRight B U) := by
  induction h with
  | nil => rw [List.map_nil, onRight_one]; exact .nil
  | cons hs _ ih =>
    rw [List.map_cons, onRight_mul]
    exact .cons (by rw [supplied_right]; exact hs.afterLeft _) ih

end Implements
end Slot
end LinearQFT
