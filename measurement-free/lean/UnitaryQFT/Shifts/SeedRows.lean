import UnitaryQFT.Shifts.SeedEncoder

/-!
Interface to the addition trees in Appendix I. The same integer matrix
describes encoding over the bits and over words of any positive width.
Trees describe the values of the outputs. The addition count is that of
the original network, where intermediate results can be shared.
-/

noncomputable section
namespace UnitaryQFT.Seed
open LinearQFT Subword Finset Matrix Batch

variable {k p : ℕ}

theorem network_nonneg {I J : Type} [Fintype I] [Fintype J] {A : Matrix J I ℤ}
    {c : ℕ} (h : Network A c) : ∀ i j, 0 ≤ A i j := by
  induction h with
  | layer h => intro i j; rcases h i j with h|h <;> simp [h]
  | seq _ _ h₁ h₂ =>
    intro i j
    rw [Matrix.mul_apply]
    exact sum_nonneg fun l _ => mul_nonneg (h₂ i l) (h₁ l j)
  | pair _ _ h₁ h₂ =>
    rintro (i|i) j
    · exact h₁ i j
    · exact h₂ i j
  | merge _ _ h₁ h₂ =>
    rintro i (j|j)
    · exact h₁ i j
    · exact h₂ i j
  | mono _ _ h => exact h

def evaluate (u : Fin k → ℤ) : Row k → ℤ
  | .zero => 0
  | .input i => u i
  | .add a b => evaluate u a + evaluate u b

theorem odd_add (x y : ℤ) : oddBit (x+y) = (oddBit x ^^ oddBit y) := by
  unfold oddBit
  by_cases hx : (2:ℤ) ∣ x <;> by_cases hy : (2:ℤ) ∣ y <;> simp [hx,hy] <;> omega

theorem evaluate_bits (x : Bits k) (v : Row k) : v.encode x = oddBit (evaluate (digits x) v) := by
  induction v with
  | zero => simp [Row.encode, evaluate, oddBit]
  | input i => cases h : x i <;> simp [Row.encode, evaluate, digits, h, oddBit]
  | add a b ha hb => rw [Row.encode, evaluate, odd_add, ha, hb]

theorem evaluate_words (x : Fin k → Word p) (v : Row k) :
    v.lift x = (evaluate (fun i => (x i).val) v : Word p) := by
  induction v with
  | zero => simp [Row.lift, evaluate]
  | input i => simp [Row.lift, evaluate]
  | add a b ha hb => rw [Row.lift, evaluate, Int.cast_add, ha, hb]

theorem times (i : Fin k) (a : ℕ) :
    ∃ v : Row k, ∀ u, evaluate u v = (a:ℤ) * u i := by
  induction a with
  | zero => exact ⟨.zero, fun _ => by simp [evaluate]⟩
  | succ a ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨.add v (.input i), fun u => by simp [evaluate,hv,add_mul]⟩

theorem represent (a : Fin k → ℤ) (ha : ∀ i, 0 ≤ a i) (s : Finset (Fin k)) :
    ∃ v : Row k, ∀ u, evaluate u v = ∑ i ∈ s, a i * u i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨.zero, fun _ => by simp [evaluate]⟩
  | @insert i s hi ih =>
    obtain ⟨x,hx⟩ := times i (a i).toNat
    obtain ⟨y,hy⟩ := ih
    exact ⟨.add x y, fun u => by rw [evaluate, sum_insert hi, hx, hy, Int.toNat_of_nonneg (ha i)]⟩

variable {I : Type}

def words (A : Matrix I (Fin k) ℤ) (x : Fin k → Word p) : I → Word p :=
  fun i => ((A *ᵥ fun j => ((x j).val : ℤ)) i : Word p)

theorem rows_of_network [Fintype I] {c : ℕ} {A : Matrix I (Fin k) ℤ} (h : Network A c) :
    ∃ R : I → Row k, encodeRows R = encode A ∧
      ∀ p : ℕ, ∀ x : Fin k → Word p, ∀ i, (R i).lift x = words A x i := by
  choose R hr using fun i => represent (A i) (network_nonneg h i) univ
  refine ⟨R,?_,?_⟩
  · funext x i
    rw [encodeRows, evaluate_bits, hr]
    rfl
  · intro p x i
    rw [evaluate_words, hr]
    rfl

/-- Concatenation of identity rows with the check matrix. -/
def full (A : Matrix I (Fin k) ℤ) : Matrix (Fin k ⊕ I) (Fin k) ℤ :=
  stack (1 : Matrix (Fin k) (Fin k) ℤ) A

theorem full_data (A : Matrix I (Fin k) ℤ) (x : Bits k) (i : Fin k) :
    encode (full A) x (.inl i) = x i := by
  change oddBit (((1 : Matrix (Fin k) (Fin k) ℤ) *ᵥ digits x) i) = _
  rw [one_mulVec]
  cases h : x i <;> simp [digits,h,oddBit]

theorem full_checks (A : Matrix I (Fin k) ℤ) (x : Bits k) (j : I) :
    encode (full A) x (.inr j) = encode A x j := rfl

end UnitaryQFT.Seed
