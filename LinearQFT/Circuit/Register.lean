import LinearQFT.Fourier.Bits

/-!
Physical binary coordinates. A mere bijection between basis states cannot
be used as a free change of layout. Each output coordinate must be one
of the original input bits. This implies that it is a permutation of the
wire positions.
-/

noncomputable section
namespace LinearQFT.Circuit

class Reg (A : Type) where
  Pos : Type
  [finite : Fintype Pos]
  [dec : DecidableEq Pos]
  enc : A ≃ (Pos → Bool)

attribute [instance] Reg.finite Reg.dec
export Reg (Pos)

def atBit {A : Type} [Reg A] (x : A) (i : Pos A) := Reg.enc x i
def width (A : Type) [Reg A] := Fintype.card (Pos A)
def zeros (A : Type) [Reg A] := (Reg.enc (A := A)).symm (fun _ => false)

variable {A B C D I : Type}

instance : Reg Bool where
  Pos := Unit
  enc := (Equiv.funUnique Unit Bool).symm

instance : Reg Unit where
  Pos := Empty
  enc := ⟨fun _ _ => false, fun _ => (), fun _ => rfl, fun _ => funext (fun x => nomatch x)⟩

instance (p : ℕ) : Reg (Word p) where
  Pos := Fin p
  enc := bitsEquiv p

instance [Reg A] [Reg B] : Reg (A × B) where
  Pos := Pos A ⊕ Pos B
  enc := (Equiv.prodCongr Reg.enc Reg.enc).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm

instance [Fintype I] [DecidableEq I] [Reg A] : Reg (I → A) where
  Pos := I × Pos A
  enc := (Equiv.piCongrRight (fun _ => Reg.enc)).trans (Equiv.curry _ _ _).symm

variable [Reg A] [Reg B] [Reg C] [Reg D]

@[simp] theorem at_zero (i : Pos A) : atBit (zeros A) i = false := by
  simp [atBit, zeros]

theorem bit_ext {x y : A} (h : ∀ i, atBit x i = atBit y i) : x = y :=
  Reg.enc.injective (funext h)

@[simp] theorem at_bool (b : Bool) (i : Unit) : atBit b i = b := rfl
@[simp] theorem at_word {p : ℕ} (x : Word p) (i : Fin p) : atBit x i = bit x i := rfl

@[simp] theorem at_inl (x : A × B) (i : Pos A) : atBit x (Sum.inl i) = atBit x.1 i := rfl
@[simp] theorem at_inr (x : A × B) (i : Pos B) : atBit x (Sum.inr i) = atBit x.2 i := rfl
@[simp] theorem at_array [Fintype I] [DecidableEq I] (x : I → A) (i : I) (j : Pos A) :
    atBit x (i,j) = atBit (x i) j := rfl

@[simp] theorem width_bool : width Bool = 1 := Fintype.card_unit
@[simp] theorem width_unit : width Unit = 0 := Fintype.card_empty
@[simp] theorem width_word (p : ℕ) : width (Word p) = p := Fintype.card_fin _
@[simp] theorem width_prod (A B : Type) [Reg A] [Reg B] :
    width (A × B) = width A + width B := Fintype.card_sum
@[simp] theorem width_array [Fintype I] [DecidableEq I] :
    width (I → A) = Fintype.card I * width A := Fintype.card_prod _ _

@[simp] theorem zeros_word (p : ℕ) : zeros (Word p) = 0 :=
  bit_ext (fun i => (at_zero i).trans (bit_zero _).symm)
@[simp] theorem zeros_bool : zeros Bool = false := bit_ext (fun i => at_zero i)
@[simp] theorem zeros_prod : zeros (A × B) = (zeros A, zeros B) := by
  apply bit_ext
  rintro (i|i) <;> simp
@[simp] theorem zeros_array [Fintype I] [DecidableEq I] :
    zeros (I → A) = (fun _ => zeros A) := by
  apply bit_ext
  rintro ⟨i,j⟩
  simp

/-- Only indices can change. No Boolean computation is permitted. -/
def Wiring (e : A ≃ B) : Prop := ∀ j : Pos B, ∃ i : Pos A, ∀ x, atBit (e x) j = atBit x i

theorem eq_width (e : A ≃ B) : width A = width B := by
  have H := Fintype.card_congr ((Reg.enc.symm.trans e).trans Reg.enc)
  simp only [Fintype.card_fun, Fintype.card_bool] at H
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) H

namespace Wiring

theorem refl (A : Type) [Reg A] : Wiring (Equiv.refl A) := fun j => ⟨j, fun _ => rfl⟩

variable {e : A ≃ B}

theorem trans {f : B ≃ C} (he : Wiring e) (hf : Wiring f) : Wiring (e.trans f) := by
  intro k
  obtain ⟨j,hj⟩ := hf k
  obtain ⟨i,hi⟩ := he j
  exact ⟨i, fun x => (hj (e x)).trans (hi x)⟩

theorem positions (he : Wiring e) :
    ∃ r : Pos B ≃ Pos A, ∀ x j, atBit (e x) j = atBit x (r j) := by
  choose r hr using he
  have hinj : Function.Injective r := by
    intro i j hij
    let y := fun k : Pos B => decide (i = k)
    obtain ⟨x,hx⟩ := (e.trans Reg.enc).surjective y
    have H := (hr i x).trans ((congrArg (atBit x) hij).trans (hr j x).symm)
    change Reg.enc (e x) i = Reg.enc (e x) j at H
    change Reg.enc (e x) = y at hx
    simpa [hx, y] using H
  exact ⟨Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, (eq_width e).symm⟩), fun x j => hr j x⟩

theorem symm (he : Wiring e) : Wiring e.symm := by
  obtain ⟨r,hr⟩ := he.positions
  intro i
  refine ⟨r.symm i, fun y => ?_⟩
  simpa using (hr (e.symm y) (r.symm i)).symm

theorem prod {f : C ≃ D} (he : Wiring e) (hf : Wiring f) :
    Wiring (Equiv.prodCongr e f) := by
  rintro (i|i)
  · obtain ⟨j,hj⟩ := he i
    exact ⟨Sum.inl j, fun x => hj x.1⟩
  · obtain ⟨j,hj⟩ := hf i
    exact ⟨Sum.inr j, fun x => hj x.2⟩

theorem comm (A B : Type) [Reg A] [Reg B] : Wiring (Equiv.prodComm A B) := by
  rintro (i|i)
  · exact ⟨Sum.inr i, fun x => rfl⟩
  · exact ⟨Sum.inl i, fun x => rfl⟩

theorem assoc (A B C : Type) [Reg A] [Reg B] [Reg C] : Wiring (Equiv.prodAssoc A B C) := by
  rintro (i|i|i)
  · exact ⟨Sum.inl (Sum.inl i), fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr i), fun _ => rfl⟩
  · exact ⟨Sum.inr i, fun _ => rfl⟩

end Wiring
end LinearQFT.Circuit
