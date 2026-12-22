import UnitaryQFT.Phases.Encoder

/-!
# Bounded-degree arithmetic programs for a matrix and its transpose

At a leaf each input feeds at most B sums and each sum reads at most
B inputs. We charge a word slot for every input and output of a leaf.
Concatenating two outputs may require copying a shared input. Its
transpose adds the two contributions at that input.
-/

noncomputable section
namespace HexagonV2.Network
open LinearQFT LinearQFT.Expanders Matrix Finset UnitaryQFT.Batch

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {c d e f n m B C : ℕ}

open scoped Classical

def fan (A : Matrix J I ℤ) (B : ℕ) :=
  ∀ i, (univ.filter fun j => A j i ≠ 0).card ≤ B

structure Sparse (A : Matrix J I ℤ) (B : ℕ) : Prop where
  binary : ∀ i j, A i j = 0 ∨ A i j = 1
  columns : fan A B
  rows : fan Aᵀ B

theorem Sparse.transpose {A : Matrix J I ℤ} (h : Sparse A B) : Sparse Aᵀ B :=
  ⟨fun i j => h.binary j i,h.rows,by simpa using h.columns⟩

inductive Program (B : ℕ) :
    {I J : Type} → [Fintype I] → [Fintype J] → Matrix J I ℤ → ℕ → ℕ → Prop
  | leaf {I J : Type} [Fintype I] [Fintype J] {A : Matrix J I ℤ} (h : Sparse A B) :
      Program B A (Fintype.card I + Fintype.card J) 1
  | seq {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {A : Matrix J I ℤ} {D : Matrix K J ℤ} {c d e f : ℕ} :
      Program B A c d → Program B D e f → Program B (D * A) (c+e) (d+f)
  | fork {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {A : Matrix J I ℤ} {D : Matrix K I ℤ} {c d e f : ℕ} :
      Program B A c d → Program B D e f →
      Program B (stack A D) (c+e+Fintype.card I) (d+f+1)
  | join {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {A : Matrix I J ℤ} {D : Matrix I K ℤ} {c d e f : ℕ} :
      Program B A c d → Program B D e f →
      Program B (stack Aᵀ Dᵀ)ᵀ (c+e+Fintype.card I) (d+f+1)
  | mono {I J : Type} [Fintype I] [Fintype J] {A : Matrix J I ℤ} {c d e f : ℕ} :
      Program B A c d → c ≤ e → d ≤ f → Program B A e f

theorem Program.transpose {A : Matrix J I ℤ} (h : Program B A c d) :
    Program B Aᵀ c d := by
  induction h with
  | leaf h => rw [add_comm]; exact .leaf h.transpose
  | seq _ _ h k => rw [transpose_mul]; simpa only [Nat.add_comm] using k.seq h
  | fork _ _ h k => simpa only [transpose_transpose] using h.join k
  | join _ _ h k => rw [transpose_transpose]; exact h.fork k
  | mono _ hc hd h => exact h.mono hc hd

end HexagonV2.Network
