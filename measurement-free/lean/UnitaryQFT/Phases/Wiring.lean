import UnitaryQFT.Phases.Projection

/-!
# Linear circuits for the binary encoder

Each primitive layer is a zero-one matrix. We charge one binary addition per
nonzero entry, counting a sum of r inputs as r additions starting at zero.
We may compose layers, concatenate two outputs, or sum the outputs of two
maps on disjoint inputs. The last operation costs one extra addition per
output. Working over the integers gives both XOR modulo two and the lift
to word additions modulo higher powers of two.
-/

noncomputable section

namespace UnitaryQFT.Batch

open Matrix Finset

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def stack (A : Matrix J I ℤ) (B : Matrix K I ℤ) : Matrix (J ⊕ K) I ℤ :=
  Matrix.of (Sum.elim A B)

def wires (A : Matrix J I ℤ) : ℕ := ∑ i, ∑ j, (A j i).natAbs

/-- An arithmetic network and an upper bound on its additions. -/
inductive Network : {I J : Type} → [Fintype I] → [Fintype J] → Matrix J I ℤ → ℕ → Prop
  | layer {I J : Type} [Fintype I] [Fintype J] {A : Matrix J I ℤ}
      (h : ∀ i j, A i j = 0 ∨ A i j = 1) : Network A (wires A)
  | seq {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {A : Matrix J I ℤ} {B : Matrix K J ℤ} {a b : ℕ} :
      Network A a → Network B b → Network (B * A) (a+b)
  | pair {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {A : Matrix J I ℤ} {B : Matrix K I ℤ} {a b : ℕ} :
      Network A a → Network B b → Network (stack A B) (a+b)
  | merge {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {A : Matrix I J ℤ} {B : Matrix I K ℤ} {a b : ℕ} :
      Network A a → Network B b → Network (stack Aᵀ Bᵀ)ᵀ (a+b+Fintype.card I)
  | mono {I J : Type} [Fintype I] [Fintype J] {A : Matrix J I ℤ} {a b : ℕ} :
      Network A a → a ≤ b → Network A b

omit [Fintype I] in
theorem merge_apply (A : Matrix I J ℤ) (B : Matrix I K ℤ) (x : J → ℤ) (y : K → ℤ) :
    (stack Aᵀ Bᵀ)ᵀ *ᵥ Sum.elim x y = A *ᵥ x + B *ᵥ y := by
  ext i
  simp [mulVec, dotProduct, Fintype.sum_sum_type, stack]

def Both (A : Matrix J I ℤ) (c : ℕ) := Network A c ∧ Network Aᵀ c

theorem both_layer {A : Matrix J I ℤ} (h : ∀ i j, A i j = 0 ∨ A i j = 1) :
    Both A (wires A) := by
  refine ⟨.layer h, ?_⟩
  have he : wires A = wires Aᵀ := by simp only [wires, transpose_apply]; rw [sum_comm]
  rw [he]
  exact .layer fun i j => h j i

theorem Both.seq {A : Matrix J I ℤ} {B : Matrix K J ℤ} {a b : ℕ}
    (hA : Both A a) (hB : Both B b) : Both (B * A) (a+b) := by
  refine ⟨hA.1.seq hB.1, ?_⟩
  rw [transpose_mul, Nat.add_comm]
  exact hB.2.seq hA.2

theorem Both.pair {A : Matrix J I ℤ} {B : Matrix K I ℤ} {a b : ℕ}
    (hA : Both A a) (hB : Both B b) : Both (stack A B) (a+b+Fintype.card I) := by
  exact ⟨(hA.1.pair hB.1).mono (Nat.le_add_right _ _), by
    simpa only [transpose_transpose] using hA.2.merge hB.2⟩

theorem Both.mono {A : Matrix J I ℤ} {a b : ℕ} (h : Both A a) (hab : a ≤ b) :
    Both A b := ⟨h.1.mono hab, h.2.mono hab⟩

theorem both_one [DecidableEq I] : Both (1 : Matrix I I ℤ) (Fintype.card I) := by
  have he : wires (1 : Matrix I I ℤ) = Fintype.card I := by
    simp [wires, Matrix.one_apply, apply_ite Int.natAbs]
  rw [← he]
  exact both_layer fun i j => by simp [Matrix.one_apply]; tauto

def wt (x : I → ℤ) := (supp 1 x).card

theorem wt_stack (A : Matrix J I ℤ) (B : Matrix K I ℤ) (x : I → ℤ) :
    wt (A *ᵥ x) ≤ wt (stack A B *ᵥ x) ∧ wt (B *ᵥ x) ≤ wt (stack A B *ᵥ x) := by
  constructor
  · exact card_le_card_of_injOn Sum.inl (fun _ hi => by simpa [mulVec, stack] using hi) Sum.inl_injective.injOn
  · exact card_le_card_of_injOn Sum.inr (fun _ hi => by simpa [mulVec, stack] using hi) Sum.inr_injective.injOn

def padding [DecidableEq J] (e : I ↪ J) : Matrix J I ℤ :=
  Matrix.of fun j i => if e i = j then 1 else 0

theorem both_padding [DecidableEq J] (e : I ↪ J) :
    Both (padding e) (Fintype.card I) := by
  have he : wires (padding e) = Fintype.card I := by
    simp [padding, wires, apply_ite Int.natAbs]
  rw [← he]
  exact both_layer fun i j => by simp [padding]; tauto

theorem wt_padding [DecidableEq J] (e : I ↪ J) (x : I → ℤ) :
    wt (padding e *ᵥ x) = wt x := by
  classical
  have he : supp 1 (padding e *ᵥ x) = (supp 1 x).map e := by
    ext j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      simp [mulVec, dotProduct, padding, ite_mul]
    · have h' := not_exists.mp h
      simp [mulVec, dotProduct, padding, h', mem_map]
  rw [wt, he, card_map]
  rfl

end UnitaryQFT.Batch
