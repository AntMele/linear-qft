import LinearQFT.Circuit.Register

/-!
# Counting the bits specified by a description

A mask specifies which of the independent fair bits must agree with
the description. All other choices are unrestricted.
-/

noncomputable section
namespace HexagonV2.Marks
open LinearQFT LinearQFT.Circuit Finset

variable {A B C I J : Type} [Reg A] [Reg B] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t : ℕ}


def Fits (mask expected guess : A) : Prop :=
  ∀ i, atBit mask i = true → atBit guess i = atBit expected i

def price (mask : A) : ℕ := ∑ i : Pos A, if atBit mask i then 1 else 0

def full (A : Type) [Reg A] := (Reg.enc (A:=A)).symm (fun _ => true)

@[simp] theorem at_full (i : Pos A) : atBit (full A) i = true := by
  simp [full,atBit]

@[simp] theorem fits_full {x y : A} : Fits (full A) x y ↔ y=x :=
  ⟨fun h => bit_ext (fun i => h i (at_full i)),by rintro rfl; exact fun _ _ => rfl⟩

@[simp] theorem price_full (A : Type) [Reg A] : price (full A) = width A := by
  simp [price,width]

@[simp] theorem fits_zero {x y : A} : Fits (zeros A) x y := by
  simp [Fits]

@[simp] theorem price_zero (A : Type) [Reg A] : price (zeros A) = 0 := by
  simp [price]

theorem price_le (x : A) : price x ≤ width A := by
  calc price x ≤ ∑ _ : Pos A, (1:ℕ) := by
         apply sum_le_sum; intro i _; split <;> omega
       _ = width A := by simp [width]

@[simp] theorem fits_prod {x y z : A × B} :
    Fits x y z ↔ Fits x.1 y.1 z.1 ∧ Fits x.2 y.2 z.2 := by
  constructor
  · intro h; exact ⟨fun i => h (.inl i),fun i => h (.inr i)⟩
  · rintro ⟨h,k⟩ (i|i); exact h i; exact k i

@[simp] theorem price_prod (x : A × B) : price x = price x.1 + price x.2 := by
  change (∑ j : Pos A ⊕ Pos B, if atBit x j then 1 else 0) = _
  rw [Fintype.sum_sum_type]
  rfl

@[simp] theorem fits_array {x y z : I → A} :
    Fits x y z ↔ ∀ i, Fits (x i) (y i) (z i) :=
  ⟨fun h i j => h (i,j),fun h ⟨i,j⟩ => h i j⟩

@[simp] theorem price_array (x : I → A) : price x = ∑ i, price (x i) := by
  change (∑ j : I × Pos A, if atBit x j then 1 else 0) = _
  rw [Fintype.sum_prod_type]
  rfl

@[simp] theorem fits_bool {b x y : Bool} : Fits b x y ↔ (b = true → y=x) :=
  ⟨fun h => h (),fun h _ => h⟩

@[simp] theorem price_bool (b : Bool) : price b = if b then 1 else 0 := by
  change (∑ _ : Unit, if b then 1 else 0) = _
  simp

@[simp] theorem fits_unit {x y z : Unit} : Fits x y z := by
  intro i; exact nomatch i

@[simp] theorem price_unit (x : Unit) : price x = 0 := by
  cases x; exact price_zero Unit

theorem fits_refl (x y : A) : Fits x y y := fun _ _ => rfl

def pin (b : Bool) (A : Type) [Reg A] : A := if b then full A else zeros A

theorem fits_pin {b : Bool} {x y : A} :
    Fits (pin b A) x y ↔ (b = true → y=x) := by cases b <;> simp [pin]

theorem price_pin (b : Bool) (A : Type) [Reg A] :
    price (pin b A) = if b then width A else 0 := by cases b <;> simp [pin]

end HexagonV2.Marks
