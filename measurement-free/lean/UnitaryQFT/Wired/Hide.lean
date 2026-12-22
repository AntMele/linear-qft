import UnitaryQFT.Wired.View

/-! Move a data register into the work pool. Its bit order is an explicit input to the generator. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {A B : Type} [Reg A] [Reg B] {n a b g : ℕ}

def extend (e : Pos B ≃ Fin b) (p : Place A n (a+b)) : Place (A × B) n a where
  data := Sum.elim p.data (fun i => (snd p).aux (e i))
  one := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (p.one h)
    · exact False.elim (p.sep i _ h)
    · exact False.elim (p.sep j _ h.symm)
    · exact congrArg Sum.inr (e.injective ((snd p).aux.injective h))
  aux := (fst p).aux
  sep := by
    rintro (i|i) j
    · exact p.sep i _
    · exact (sep p j (e i)).symm

open scoped Classical in
noncomputable def fill (p : Place A n (a+b)) (x : A → State n)
    (e : Pos B ≃ Fin b) (y : A × B) (j : Fin n) : Bool :=
  if h : ∃ i, (snd p).aux i = j then atBit y.2 (e.symm h.choose) else x y.1 j

variable {p : Place A n (a+b)} {x : A → State n}

theorem fill_aux (e : Pos B ≃ Fin b) (y : A × B) (i : Fin b) :
    fill p x e y ((snd p).aux i) = atBit y.2 (e.symm i) := by
  have he : ∃ j, (snd p).aux j = (snd p).aux i := ⟨i,rfl⟩
  rw [fill,dif_pos he,(snd p).aux.injective he.choose_spec]

theorem fill_holds (e : Pos B ≃ Fin b) (hx : Holds p x) :
    Holds (extend e p) (fill p x e) where
  read := by
    rintro y (i|i)
    · change fill p x e y (p.data i) = atBit y.1 i
      rw [fill,dif_neg,hx.read]
      rintro ⟨k,hk⟩
      exact p.sep i _ hk.symm
    · change fill p x e y ((snd p).aux (e i)) = atBit y.2 i
      rw [fill_aux,Equiv.symm_apply_apply]
  clean := by
    intro y i
    change fill p x e y ((fst p).aux i) = false
    rw [fill,dif_neg]
    · exact (hfst hx).clean _ _
    rintro ⟨k,hk⟩
    exact sep p i k hk.symm
  extra := by
    intro y z k hk
    have hu : ¬∃ i, (snd p).aux i = k := by
      rintro ⟨i,hi⟩
      obtain ⟨j,rfl⟩ := e.surjective i
      exact hk (.inr j) hi
    rw [fill,fill,dif_neg hu,dif_neg hu]
    exact hx.extra _ _ _ (fun i => hk (.inl i))

theorem fill_zero (e : Pos B ≃ Fin b) (hx : Holds p x) (y : A) :
    fill p x e (y,zeros B) = x y := by
  funext k
  by_cases hk : ∃ i, (snd p).aux i = k
  · obtain ⟨i,rfl⟩ := hk
    rw [fill_aux,(hsnd hx).clean,at_zero]
  · rw [fill,dif_neg hk]

def hide (e : Pos B ≃ Fin b) (c : Circuit (A × B)) : Circuit A :=
  ⟨c.aux+b,fun p => c.emit (extend e p)⟩

variable {c : Circuit (A × B)} {U : Sq (A × B)}

theorem Size.hide (h : Size c g) (e : Pos B ≃ Fin b) : Size (Wired.hide e c) (g+b) :=
  ⟨Nat.add_le_add_right h.space _,fun p => (h.length (extend e p)).trans (Nat.le_add_right _ _)⟩

theorem Has.hide (h : Has c U) (e : Pos B ≃ Fin b) :
    Has (Wired.hide e c) (U.submatrix (fun i => (i,zeros B)) (fun i => (i,zeros B))) := by
  constructor
  · intro n p x hx i j
    have hh := h.entry _ _ (fill_holds e hx) (i,zeros B) (j,zeros B)
    rw [fill_zero e hx,fill_zero e hx] at hh
    exact hh
  · intro n p
    apply (h.keeps (extend e p)).change (q:=p)
    intro k hk
    refine ⟨?_,fun _ => hk.2 _⟩
    rintro (i|i)
    · exact hk.1 i
    · exact hk.2 _

end UnitaryQFT.Preprocessing.Wired
