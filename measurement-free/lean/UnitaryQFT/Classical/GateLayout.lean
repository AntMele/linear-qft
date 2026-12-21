import UnitaryQFT.Classical.Gate
import LinearQFT.Circuit.Reversible

/-! A list operates on a chosen set of data wires and a disjoint pool
of clean wires. The other wires can hold arbitrary spectator bits. -/
noncomputable section
namespace UnitaryQFT.Preprocessing
open LinearQFT LinearQFT.Circuit Matrix

namespace Assembly
variable {A B : Type} [Reg A] [Reg B] {n a b : ℕ}

structure Layout (A : Type) [Reg A] (n a : ℕ) where
  data : Pos A → Fin n
  one : Function.Injective data
  aux : Fin a ↪ Fin n
  sep : ∀ i j, data i ≠ aux j

structure Holds (p : Layout A n a) (x : A → Fin n → Bool) : Prop where
  read : ∀ y i, x y (p.data i) = atBit y i
  extra : ∀ y z j, (∀ i, p.data i ≠ j) → x y j = x z j
  clean : ∀ y j, x y (p.aux j) = false

def Layout.take (p : Layout A n a) (h : b ≤ a) : Layout A n b where
  data := p.data
  one := p.one
  aux := (Fin.castLEEmb h).trans p.aux
  sep i j := p.sep i (j.castLE h)

theorem Holds.take {p : Layout A n a} {x : A → Fin n → Bool} (hx : Holds p x)
    (h : b ≤ a) : Holds (p.take h) x :=
  ⟨hx.read,hx.extra,fun y j => hx.clean y (j.castLE h)⟩

def Layout.left (p : Layout (A × B) n a) : Layout A n a where
  data i := p.data (.inl i)
  one := fun _ _ h => Sum.inl.inj (p.one h)
  aux := p.aux
  sep i := p.sep (.inl i)

theorem Holds.left {p : Layout (A × B) n a} {x : A × B → Fin n → Bool}
    (hx : Holds p x) (t : B) : Holds p.left (fun y => x (y,t)) where
  read y i := hx.read (y,t) (.inl i)
  clean y j := hx.clean (y,t) j
  extra y z j hj := by
    by_cases h : ∃ i : Pos B, p.data (.inr i) = j
    · obtain ⟨i,rfl⟩ := h
      rw [hx.read,hx.read]
      rfl
    · apply hx.extra
      rintro (i | i)
      · exact hj i
      · exact fun hi => h ⟨i,hi⟩

def Layout.rename (p : Layout B n a) (r : Pos A ≃ Pos B) : Layout A n a where
  data i := p.data (r i)
  one := fun _ _ h => r.injective (p.one h)
  aux := p.aux
  sep i := p.sep (r i)

theorem Holds.rename {p : Layout B n a} {x : B → Fin n → Bool} (hx : Holds p x)
    (e : B ≃ A) (r : Pos A ≃ Pos B) (hr : ∀ y i, atBit (e y) i = atBit y (r i)) :
    Holds (p.rename r) (fun y => x (e.symm y)) where
  read y i := by
    change x (e.symm y) (p.data (r i)) = _
    rw [hx.read,←hr,e.apply_symm_apply]
  clean y j := hx.clean _ j
  extra y z j hj := by
    apply hx.extra
    intro i
    obtain ⟨k,rfl⟩ := r.surjective i
    exact hj k

def pos (A : Type) [Reg A] : Pos A ≃ Fin (width A) := Fintype.equivFin _

def idx (a : ℕ) (i : Pos B) : Fin (a + width B) := finSumFinEquiv (.inr (pos B i))

theorem idx_injective (a : ℕ) : Function.Injective (idx (B:=B) a) := by
  intro i j h
  exact (pos B).injective (Sum.inr.inj (finSumFinEquiv.injective h))

def Layout.extend (p : Layout A n (a + width B)) : Layout (A × B) n a where
  data := Sum.elim p.data (fun i => p.aux (idx a i))
  one := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (p.one h)
    · exact False.elim (p.sep i _ h)
    · exact False.elim (p.sep j _ h.symm)
    · exact congrArg Sum.inr (idx_injective a (p.aux.injective h))
  aux := (Function.Embedding.inl.trans finSumFinEquiv.toEmbedding).trans p.aux
  sep := by
    rintro (i|i) j
    · exact p.sep i _
    · change p.aux (idx a i) ≠ p.aux (finSumFinEquiv (.inl j))
      intro h
      cases finSumFinEquiv.injective (p.aux.injective h)

open scoped Classical in
def extendData (p : Layout A n (a + width B)) (x : A → Fin n → Bool)
    (y : A × B) (j : Fin n) : Bool :=
  if h : ∃ i : Pos B, p.aux (idx a i) = j then atBit y.2 h.choose else x y.1 j

variable {p : Layout A n (a + width B)} {x : A → Fin n → Bool}

theorem extend_mem (y : A × B) (i : Pos B) :
    extendData p x y (p.aux (idx a i)) = atBit y.2 i := by
  have h : ∃ k : Pos B, p.aux (idx a k) = p.aux (idx a i) := ⟨i,rfl⟩
  rw [extendData,dif_pos h,idx_injective a (p.aux.injective h.choose_spec)]

theorem Holds.extend (hx : Holds p x) : Holds p.extend (extendData p x) where
  read := by
    rintro y (i|i)
    · change extendData p x y (p.data i) = atBit y.1 i
      rw [extendData,dif_neg, hx.read]
      rintro ⟨j,h⟩
      exact p.sep i _ h.symm
    · exact extend_mem y i
  extra := by
    intro y z j hj
    have h : ¬∃ i : Pos B, p.aux (idx a i) = j := by
      rintro ⟨i,hi⟩
      exact hj (.inr i) hi
    rw [extendData,extendData,dif_neg h,dif_neg h]
    exact hx.extra _ _ _ (fun i => hj (.inl i))
  clean := by
    intro y j
    change extendData p x y (p.aux (finSumFinEquiv (.inl j))) = false
    rw [extendData,dif_neg,hx.clean]
    rintro ⟨i,h⟩
    cases finSumFinEquiv.injective (p.aux.injective h)

theorem Holds.reset (hx : Holds p x) (y : A) :
    extendData p x (y,zeros B) = x y := by
  funext j
  by_cases h : ∃ i : Pos B, p.aux (idx a i) = j
  · obtain ⟨i,rfl⟩ := h
    rw [extend_mem,hx.clean,at_zero]
  · rw [extendData,dif_neg h]

end Assembly
end UnitaryQFT.Preprocessing
