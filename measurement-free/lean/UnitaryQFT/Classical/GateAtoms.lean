import UnitaryQFT.Classical.GateLayout

/-! The three instruction matrices act on the specified coordinates.
The remaining coordinates are unchanged for every input basis state. -/
noncomputable section
namespace UnitaryQFT.Preprocessing.Assembly
open LinearQFT LinearQFT.Circuit Matrix

variable {n a : ℕ} {p : Layout Bool n a} {x : Bool → Fin n → Bool}

theorem bit_read (hx : Holds p x) (y : Bool) : x y (p.data ()) = y := hx.read y ()

theorem bit_update (hx : Holds p x) (y z : Bool) :
    Function.update (x y) (p.data ()) z = x z := by
  funext j
  by_cases h : j = p.data ()
  · rw [h,Function.update_self,bit_read hx]
  · rw [Function.update_of_ne h]
    apply hx.extra
    rintro ⟨⟩
    exact Ne.symm h

theorem on_H (hx : Holds p x) :
    (Gate.H (p.data ())).matrix * move x = move x * hadamard := by
  ext z y
  rw [move_col,Gate.matrix,Matrix.of_apply,bit_read hx,bit_update hx,
    Matrix.mul_apply,Finset.sum_eq_single (z (p.data ()))]
  · simp [move,ite_mul]
  · intro b _ hb
    have hz : z ≠ x b := by
      intro h
      rw [h,bit_read hx] at hb
      exact hb rfl
    simp [move,hz]
  · simp

theorem on_T (hx : Holds p x) :
    (Gate.T (p.data ())).matrix * move x = move x * Compiler.T := by
  ext z y
  rw [Gate.matrix,Matrix.diagonal_mul,Compiler.T,rotation,Matrix.mul_diagonal]
  by_cases h : z = x y
  · rw [h,bit_read hx]
    simp [move]
  · simp [move,h]

variable {r : Layout (Bool × Bool) n a} {u : Bool × Bool → Fin n → Bool}

theorem cnot_update (hu : Holds r u) (y : Bool × Bool) :
    Function.update (u y) (r.data (.inr ())) (u y (r.data (.inr ())) ^^
      u y (r.data (.inl ()))) = u (cx y) := by
  funext j
  by_cases h : j = r.data (.inr ())
  · rw [h,Function.update_self,hu.read,hu.read,hu.read]
    rfl
  · rw [Function.update_of_ne h]
    by_cases h' : j = r.data (.inl ())
    · rw [h',hu.read,hu.read]
      rfl
    · apply hu.extra
      rintro (⟨⟩|⟨⟩)
      · exact Ne.symm h'
      · exact Ne.symm h

theorem on_CNOT (hu : Holds r u) (h : r.data (.inl ()) ≠ r.data (.inr ())) :
    (Gate.CNOT (r.data (.inl ())) (r.data (.inr ())) h).matrix * move u =
      move u * perm cx := by
  rw [←move_perm, move_mul]
  ext z y
  rw [move_col,Gate.matrix,Matrix.of_apply,cnot_update hu]
  rfl

end UnitaryQFT.Preprocessing.Assembly
