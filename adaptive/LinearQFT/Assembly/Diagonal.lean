import LinearQFT.Assembly.Reversible
import LinearQFT.Circuit.Diagonal

/-! Addressed one- and two-wire projections and products of phases. -/

noncomputable section
namespace LinearQFT.Assembly
open Circuit Matrix

variable {A B I : Type} [Reg A] [Reg B]
  {S : Set Wire} {x : Frame A} {y : Frame B} {t u : Tape} {d : ℕ}

def remove [Fintype I] [DecidableEq I] (x : I → Frame A) (i : I) :
    Frame ({j : I // j ≠ i} → A) := array fun j => x j.val

theorem View.split [Fintype I] [DecidableEq I] (x : I → Frame A) (i : I) :
    View (Equiv.funSplitAt i A) (array x) (pair (x i) (remove x i)) := by
  rintro (j|⟨k,j⟩)
  · exact ⟨(i,j),rfl,fun _ => rfl⟩
  · exact ⟨(k.val,j),rfl,fun _ => rfl⟩

def except (x : Frame A) (i : Pos A) : Frame ({j : Pos A // j ≠ i} → Bool) :=
  array fun j => one (x j.val)

theorem View.single (x : Frame A) (i : Pos A) :
    View (singleOut i) x (pair (one (x i)) (except x i)) := by
  rintro (a|⟨j,r⟩)
  · exact ⟨i,rfl,fun _ => rfl⟩
  · exact ⟨j.val,rfl,fun _ => rfl⟩

theorem View.two (x : Frame A) (i j : Pos A) (h : j ≠ i) :
    View (splitPair i j h) x (pair (pair (one (x i)) (one (x j)))
      (remove (fun k : {k : Pos A // k ≠ i} => one (x k.val)) ⟨j,h⟩)) :=
  ((single x i).trans ((refl _).prod (split _ _))).trans (assoc _ _ _).symm

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def Diag (S : Set Wire) (x : Frame A) (f : A → ℂ) (t : Tape) := Emit S x (diagonal f) t

namespace Diag
variable {f r : A → ℂ}

theorem emit (h : Diag S x f t) : Emit S x (diagonal f) t := h
theorem tape (h : Diag S x f t) (he : t = u) : Diag S x f u := he ▸ h

theorem change (h : Diag S x f t) (hr : ∀ z, f z = r z) : Diag S x r t :=
  (funext hr : f = r) ▸ h

theorem mul (h : Diag S x f t) (hr : Diag S x r u) :
    Diag S x (fun z => f z * r z) (t ++ u) := by
  apply (h.emit.seq hr.emit).change
  rw [diagonal_mul_diagonal]
  simp [mul_comm]

theorem trivial : Diag S x (fun _ => 1) [] := by
  apply Emit.skip.change
  simp

theorem prod (l : List I) (f : I → A → ℂ) (g : I → Tape)
    (h : ∀ i ∈ l, Diag S x (f i) (g i)) :
    Diag S x (fun z => (l.map (fun i => f i z)).prod) (l.flatMap g) := by
  induction l with
  | nil => exact trivial
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,List.flatMap_cons]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem all [Fintype I] (l : List I) (hl : Lists l) (f : I → A → ℂ) (g : I → Tape)
    (h : ∀ i, Diag S x (f i) (g i)) :
    Diag S x (fun z => ∏ i, f i z) (l.flatMap g) := by
  classical
  apply (prod l f g (fun i _ => h i)).change
  intro z
  have he : l.toFinset = Finset.univ := by ext i; simp [hl.2]
  rw [← he,List.prod_toFinset _ hl.1]

theorem view (h : Diag S x f t) {e : B ≃ A} (he : View e y x) :
    Diag S y (fun z => f (e z)) t := by
  apply (h.emit.view he).change
  ext i j
  simp [diagonal_apply]

theorem left (h : Diag S x f t) (y : Frame B) : Diag S (pair x y) (fun z => f z.1) t := by
  apply (h.emit.left y).change
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hh : a = b <;> simp [onLeft_apply, diagonal_apply, hh]

theorem right (h : Diag S x f t) (y : Frame B) : Diag S (pair y x) (fun z => f z.2) t :=
  (h.left y).view (View.comm _ _)

theorem through (h : Diag S x f t) {e : A → A} (he : Rev S x e u) (hu : UnitaryTape u) :
    Diag S x (fun z => f (e z)) (u ++ t ++ undo u) := by
  apply ((he.emit.seq h.emit).seq (he.emit.adjoint hu)).change
  have E : diagonal f * move e = move e * diagonal (fun z => f (e z)) := by
    ext i j
    rw [diagonal_mul, mul_diagonal]
    by_cases hij : i = e j
    · subst i; simp [move]
    · simp [move,hij]
  rw [E, ← Matrix.mul_assoc, he.emit.iso.gram, Matrix.one_mul]

theorem single (i : Wire) (z : Word d) :
    Diag S (one i) (fun b => if b then χ z else 1) [turn i z] :=
  Emit.phase z

theorem wire (x : Frame A) (i : Pos A) (z : Word d) :
    Diag S x (fun a => if atBit a i then χ z else 1) [turn (x i) z] :=
  ((single _ z).left _).view (View.single x i)

theorem parity (i j : Wire) (z : Word d) :
    Diag S (pair (one i) (one j)) (fun a => if a.2 ^^ a.1 then χ z else 1)
      [.cx i j,turn j z,.cx i j] :=
  ((single j z).right (one i)).through (Rev.cx i j) (by simp [UnitaryTape,Pulse.direct])

end Diag
end LinearQFT.Assembly
