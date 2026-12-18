import LinearQFT.Assembly.Emit
import LinearQFT.Circuit.Reversible

/-! Address-preserving assembly rules for reversible maps. -/

noncomputable section
namespace LinearQFT.Assembly
open Circuit Matrix

variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  {S T : Set Wire} {x : Frame A} {y : Frame B} {f r : A → A} {t u : Tape}

def Rev (S : Set Wire) (x : Frame A) (f : A → A) (t : Tape) := Emit S x (move f) t

namespace Rev

theorem emit (h : Rev S x f t) : Emit S x (move f) t := h
theorem tape (h : Rev S x f t) (he : t = u) : Rev S x f u := he ▸ h

theorem permute {e : A ≃ A} (h : Rev S x f t) (he : ∀ a, f a = e a) :
    Emit S x (perm e) t := by
  rw [← move_perm,← show f = ⇑e from funext he]
  exact h

theorem change (h : Rev S x f t) (he : ∀ a, f a = r a) : Rev S x r t :=
  (funext he : f = r) ▸ h

theorem skip : Rev S x (fun a => a) [] := by
  apply Emit.skip.change
  ext; simp [move, Matrix.one_apply]

theorem flip (i : Wire) : Rev S (one i) (fun b => !b) [.X i] := Emit.X

theorem cx (i j : Wire) :
    Rev S (pair (one i) (one j)) (fun z => (z.1,z.2 ^^ z.1)) [.cx i j] :=
  Emit.cnot

theorem seq (h : Rev S x f t) (hr : Rev S x r u) :
    Rev S x (fun z => r (f z)) (t ++ u) :=
  (h.emit.seq hr.emit).change (move_mul _ _)

theorem left (h : Rev S x f t) (y : Frame B) :
    Rev S (pair x y) (fun z : A × B => (f z.1,z.2)) t :=
  (h.emit.left y).change (move_left f)

theorem right (h : Rev S x f t) (y : Frame B) :
    Rev S (pair y x) (fun z : B × A => (z.1,f z.2)) t :=
  (h.emit.right y).change (move_right f)

theorem view (h : Rev S x f t) {e : B ≃ A} (he : View e y x) :
    Rev S y (fun z => e.symm (f (e z))) t :=
  (h.emit.view he).change (move_view _ _)

theorem inverse (h : Rev S x f t) (ht : UnitaryTape t) (hr : ∀ z, r (f z) = z) :
    Rev S x r (undo t) := by
  have I : move r * move f = 1 := by
    rw [move_mul, (funext hr : (fun z => r (f z)) = fun z => z)]
    ext; simp [move, Matrix.one_apply]
  apply (h.emit.adjoint ht).change
  rw [← Matrix.one_mul (move f)ᴴ, ← I, Matrix.mul_assoc,
    Matrix.mul_eq_one_comm.mp h.emit.iso.gram, Matrix.mul_one]

theorem clean {F : A × B → A × B} {l : List (Pos B)} (hy : Owned S y) (hl : Lists l)
    (h : Rev (S \ Set.range y) (pair x y) F t) (he : ∀ z, F (z,zeros B) = (f z,zeros B)) :
    Rev S x f (clear y l ++ t) := by
  apply Emit.clean hy hl h.emit
  rw [zero_move,move_mul,move_mul]
  exact congrArg move (funext he)

end Rev
end LinearQFT.Assembly
