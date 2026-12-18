import LinearQFT.Circuit.Inverse

/-!
Cost proofs for reversible classical functions are checked as matrix
equalities, so the resulting gates also act correctly in superposition.
-/

noncomputable section
namespace LinearQFT.Circuit
open Matrix Finset

variable {A B C : Type}

def move [DecidableEq B] (f : A → B) : Op A B :=
  of fun y x => if y = f x then 1 else 0

section
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq C]

omit [Fintype A] [Fintype B] [DecidableEq A] in
theorem move_perm (e : A ≃ B) : move e = perm e := rfl

omit [Fintype A] [DecidableEq A] in
theorem move_mul (g : B → C) (f : A → B) : move g * move f = move (fun z => g (f z)) := by
  ext i j
  simp [Matrix.mul_apply, move, mul_ite]

omit [Fintype A] [DecidableEq A] [DecidableEq C] in
theorem move_col (U : Op B C) (f : A → B) (i : C) (j : A) :
    (U * move f) i j = U i (f j) := by
  simp [Matrix.mul_apply, move, mul_ite]

omit [Fintype A] [Fintype B] in
theorem move_left (f : A → A) :
    onLeft (move f) B = move (fun z : A × B => (f z.1,z.2)) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases hh : x = y <;> simp [onLeft_apply, move, hh]

omit [Fintype A] [Fintype B] in
theorem move_right (f : A → A) :
    onRight B (move f) = move (fun z : B × A => (z.1,f z.2)) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases hh : i = j <;> simp [onRight_apply, move, hh]

omit [Fintype A] [Fintype B] in
theorem move_view (e : B ≃ A) (f : A → A) :
    (move f).submatrix e e = move (fun z => e.symm (f (e z))) := by
  ext i j
  simp [move, Equiv.eq_symm_apply]

omit [Fintype A] [Fintype B] in
theorem zero_move [Reg B] : zeroIn A B = move (fun a : A => (a,zeros B)) := by
  ext ⟨x,y⟩ i
  by_cases h : x = i <;> simp [zeroIn, appendKet, move, h, eq_comm]

end

variable [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
variable {P g a k b : ℕ}

def Reversible (P : ℕ) (f : A → A) (g a : ℕ) := Gates P (move f) g a

namespace Reversible
variable {f r : A → A}

theorem gate (h : Reversible P f g a) : Gates P (move f) g a := h

theorem permute {e : A ≃ A} (h : Reversible P f g a) (he : ∀ x, f x = e x) :
    Gates P (perm e) g a := by
  rw [← move_perm, ← (funext he : f = ⇑e)]
  exact h

theorem change (h : Reversible P f g a) (he : ∀ x, f x = r x) :
    Reversible P r g a := (funext he : f = r) ▸ h

theorem mono (h : Reversible P f g a) (hg : g ≤ k) (ha : a ≤ b) :
    Reversible P f k b := h.gate.mono hg ha

theorem skip : Reversible P (fun z : A => z) 0 0 := by
  have he : move (fun z : A => z) = 1 := by ext; simp [move, Matrix.one_apply]
  exact Gates.skip.congr he.symm

theorem x : Reversible P (fun b => !b) 1 0 := Gates.X
theorem cnot : Reversible P (fun z : Bool × Bool => (z.1,z.2 ^^ z.1)) 1 0 := Gates.cnot

theorem seq (h : Reversible P f g a) (hr : Reversible P r k b) :
    Reversible P (fun z => r (f z)) (g+k) (max a b) := by
  rw [Nat.add_comm, max_comm]
  exact (hr.gate.mul h.gate).congr (move_mul _ _)

theorem left (h : Reversible P f g a) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    Reversible P (fun z : A × B => (f z.1,z.2)) g a :=
  (h.gate.left B).congr (move_left f)

theorem right (h : Reversible P f g a) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    Reversible P (fun z : B × A => (z.1,f z.2)) g a :=
  (h.gate.right B).congr (move_right f)

theorem view (h : Reversible P f g a) {e : B ≃ A} (he : Wiring e) :
    Reversible P (fun z => e.symm (f (e z))) g a :=
  (h.gate.view he).congr (move_view _ _)

theorem inverse (h : Reversible P f g a) (hr : ∀ z, r (f z) = z) :
    Reversible P r g a := by
  have I : move r * move f = 1 := by
    rw [move_mul, (funext hr : (fun z => r (f z)) = fun z => z)]
    ext; simp [move, Matrix.one_apply]
  have E : (move f)ᴴ = move r := by
    have H := h.gate.iso.gram
    rw [← Matrix.one_mul (move f)ᴴ, ← I, Matrix.mul_assoc,
      Matrix.mul_eq_one_comm.mp H, Matrix.mul_one]
  exact h.gate.adjoint.congr E

theorem clean {F : A × B → A × B} (h : Reversible P F g a)
    (he : ∀ z, F (z,zeros B) = (f z,zeros B)) :
    Reversible P f (g + width B) (a + width B) := by
  apply h.gate.clean
  rw [zero_move, move_mul, move_mul]
  exact congrArg move (funext he)

end Reversible
end LinearQFT.Circuit
