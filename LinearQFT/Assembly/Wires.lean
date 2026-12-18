import LinearQFT.Circuit.Layout

/-!
Physical wire names for the instruction stream. A wire is named by a
register and a bit position. The data register never changes its name.
Only two banks of checks are needed since consecutive rounds alternate
their roles. All views below preserve the actual name of every wire.
-/

namespace LinearQFT.Assembly
open Circuit

inductive Register
  | data
  | transfer
  | padding
  | carry
  | payload (copy : ℕ) (half : Bool)
  | check (bank : Bool) (copy : ℕ) (half : Bool)
deriving DecidableEq, Repr

structure Wire where
  reg : Register
  bit : ℕ
deriving DecidableEq, Repr

structure Span where
  reg : Register
  start : ℕ
deriving DecidableEq, Repr

def Span.get (w : Span) (i : ℕ) : Wire := ⟨w.reg,w.start+i⟩
def Span.drop (w : Span) (n : ℕ) : Span := ⟨w.reg,w.start+n⟩

@[simp] theorem Span.drop_get (w : Span) (n i : ℕ) : (w.drop n).get i = w.get (n+i) := by
  simp [drop,get,add_assoc]

@[simp] theorem Span.drop_zero (w : Span) : w.drop 0 = w := by simp [drop]

@[simp] theorem Span.drop_add (w : Span) (i j : ℕ) : (w.drop i).drop j = w.drop (i+j) := by
  simp [drop,add_assoc]

abbrev Frame (A : Type) [Reg A] := Pos A → Wire

def one (w : Wire) : Frame Bool := fun _ => w
def word (w : Span) (p : ℕ) : Frame (Word p) := fun i : Fin p => w.get i

variable {A B C D I : Type} [Reg A] [Reg B] [Reg C] [Reg D]

def pair (x : Frame A) (y : Frame B) : Frame (A × B) := Sum.elim x y
def array [Fintype I] [DecidableEq I] (x : I → Frame A) : Frame (I → A) :=
  fun i : I × Pos A => x i.1 i.2

@[simp] theorem pair_l (x : Frame A) (y : Frame B) (i : Pos A) :
    pair x y (.inl i) = x i := rfl
@[simp] theorem pair_r (x : Frame A) (y : Frame B) (i : Pos B) :
    pair x y (.inr i) = y i := rfl
@[simp] theorem array_at [Fintype I] [DecidableEq I] (x : I → Frame A) (i : I) (j : Pos A) :
    array x (i,j) = x i j := rfl
@[simp] theorem one_at (w : Wire) (i : Unit) : one w i = w := rfl
@[simp] theorem word_at (w : Span) (p : ℕ) (i : Fin p) : word w p i = w.get i := rfl

/-- A view must preserve both bit values and addresses. -/
def View (e : A ≃ B) (x : Frame A) (y : Frame B) : Prop :=
  ∀ j : Pos B, ∃ i : Pos A, y j = x i ∧ ∀ z, atBit (e z) j = atBit z i

namespace View
variable {e : A ≃ B} {x : Frame A} {y : Frame B} {z : Frame C}

theorem wiring (h : View e x y) : Wiring e := by
  intro j
  obtain ⟨i,_,hi⟩ := h j
  exact ⟨i,hi⟩

theorem refl (x : Frame A) : View (Equiv.refl A) x x := fun i => ⟨i,rfl,fun _ => rfl⟩

theorem trans {f : B ≃ C} (he : View e x y) (hf : View f y z) : View (e.trans f) x z := by
  intro k
  obtain ⟨j,hj,hv⟩ := hf k
  obtain ⟨i,hi,hu⟩ := he j
  exact ⟨i,hj.trans hi, fun a => (hv (e a)).trans (hu a)⟩

theorem positions (he : View e x y) :
    ∃ r : Pos B ≃ Pos A, ∀ j, y j = x (r j) ∧ ∀ z, atBit (e z) j = atBit z (r j) := by
  choose r hr using he
  have hinj : Function.Injective r := by
    intro i j hij
    let bits := fun k : Pos B => decide (i = k)
    obtain ⟨a,ha⟩ := (e.trans Reg.enc).surjective bits
    have H := ((hr i).2 a).trans ((congrArg (atBit a) hij).trans ((hr j).2 a).symm)
    change Reg.enc (e a) i = Reg.enc (e a) j at H
    change Reg.enc (e a) = bits at ha
    simpa [ha,bits] using H
  exact ⟨Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, (eq_width e).symm⟩),hr⟩

theorem symm (he : View e x y) : View e.symm y x := by
  obtain ⟨r,hr⟩ := he.positions
  intro i
  refine ⟨r.symm i,?_,fun a => ?_⟩
  · simpa using (hr (r.symm i)).1.symm
  · simpa using ((hr (r.symm i)).2 (e.symm a)).symm

theorem prod {f : C ≃ D} {t : Frame D} (he : View e x y) (hf : View f z t) :
    View (Equiv.prodCongr e f) (pair x z) (pair y t) := by
  rintro (i|i)
  · obtain ⟨j,hj,h⟩ := he i
    exact ⟨Sum.inl j,hj,fun a => h a.1⟩
  · obtain ⟨j,hj,h⟩ := hf i
    exact ⟨Sum.inr j,hj,fun a => h a.2⟩

theorem comm (x : Frame A) (y : Frame B) : View (Equiv.prodComm _ _) (pair x y) (pair y x) := by
  rintro (i|i)
  · exact ⟨Sum.inr i,rfl,fun _ => rfl⟩
  · exact ⟨Sum.inl i,rfl,fun _ => rfl⟩

theorem assoc (x : Frame A) (y : Frame B) (z : Frame C) :
    View (Equiv.prodAssoc _ _ _) (pair (pair x y) z) (pair x (pair y z)) := by
  rintro (i|i|i)
  · exact ⟨Sum.inl (Sum.inl i),rfl,fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr i),rfl,fun _ => rfl⟩
  · exact ⟨Sum.inr i,rfl,fun _ => rfl⟩

theorem swapLast (x : Frame A) (y : Frame B) (z : Frame C) :
    View (((Equiv.prodAssoc A B C).trans
      (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm _ _))).trans
      (Equiv.prodAssoc _ _ _).symm) (pair (pair x y) z) (pair (pair x z) y) :=
  ((assoc _ _ _).trans ((refl _).prod (comm _ _))).trans (assoc _ _ _).symm

end View
end LinearQFT.Assembly
