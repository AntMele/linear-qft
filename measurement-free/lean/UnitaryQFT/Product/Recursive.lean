import UnitaryQFT.Product.Checks

/-! Recursing on half as many pairs, as in Appendix G.  The first
check reduces the weight by a factor of four.  The second uses the
returned zero labels to annihilate the remaining reserved labels. -/
noncomputable section
namespace UnitaryQFT.Product
open Finset Matrix

variable {M : ℕ} {I K J T L R N : Type}

def outside (R : Type) (A : Matrix J I (ZMod M)) : Matrix J (R ⊕ I) (ZMod M) :=
  Matrix.of (fun j => Sum.elim (fun _ => 0) (A j))

variable [Fintype I] [Fintype R]

theorem outside_mul (A : Matrix J I (ZMod M)) (B : Matrix T I (ZMod M)) :
    outside R A * (outside R B)ᵀ = A * Bᵀ := by
  ext i j
  simp [outside,Matrix.mul_apply,Fintype.sum_sum_type]

theorem outside_vec (A : Matrix J I (ZMod M)) (u : Grid M (R ⊕ I)) :
    outside R A *ᵥ u = A *ᵥ (u ∘ Sum.inr) := by
  ext i
  simp [outside,mulVec,dotProduct,Fintype.sum_sum_type]

variable [DecidableEq R]
theorem outside_zero {A : Matrix J I (ZMod M)} {U : Matrix K I (ZMod M)}
    (h : A * Uᵀ = 0) : outside R A * (fromBlocks (1 : Matrix R R (ZMod M)) 0 0 U)ᵀ = 0 := by
  ext i j
  cases j with
  | inl j => simp [outside,Matrix.mul_apply,Fintype.sum_sum_type]
  | inr j =>
    simpa [outside,Matrix.mul_apply,Fintype.sum_sum_type] using congrArg (fun X => X i j) h

namespace Check
variable [DecidableEq K] (f : Check M I K J)

def reserve (R : Type) [Fintype R] [DecidableEq R] : Check M (R ⊕ I) (R ⊕ K) J where
  U := fromBlocks 1 0 0 f.U
  V := fromBlocks 1 0 0 f.V
  A := outside R f.A
  B := outside R f.B
  uv := by simp [fromBlocks_transpose,fromBlocks_multiply,f.uv]
  ab := by rw [outside_mul,f.ab]
  av := outside_zero f.av
  bu := outside_zero f.bu

omit [DecidableEq K] in
theorem reserve_vec (F : Matrix K I (ZMod M)) (u : Grid M (R ⊕ I)) :
    (fromBlocks (1 : Matrix R R (ZMod M)) 0 0 F) *ᵥ u =
      Sum.elim (u ∘ Sum.inl) (F *ᵥ (u ∘ Sum.inr)) := by
  simp [fromBlocks_mulVec]

theorem good_reserve {u v : Grid M (R ⊕ I)} :
    (f.reserve R).good u v ↔ f.good (u ∘ Sum.inr) (v ∘ Sum.inr) := by
  simp only [good,reserve,outside_vec]

variable [Fintype K] [Fintype L] [DecidableEq L]
  (sub : Check M K L T) (back : Check M (R ⊕ L) R N)

def descend : Check M (R ⊕ I) R ((J ⊕ T) ⊕ N) :=
  ((f.thenCheck sub).reserve R).thenCheck back

def kills (w : Grid M I → Grid M I → ℕ) (b : ℕ) : Prop :=
  ∀ u v, w u v ≤ b → f.good u v → f.U *ᵥ u = 0 ∧ f.V *ᵥ v = 0

/-- Only the reserved and tested labels enter the weight budget.
The two tests see disjoint seed coordinates and hence must both pass. -/
theorem descend_kills (w : Grid M I → Grid M I → ℕ) (W : Grid M K → Grid M K → ℕ)
    (r : Grid M R → Grid M R → ℕ) (b : ℕ)
    (down : ∀ u v, w u v ≤ b → f.good u v → 4 * W (f.U *ᵥ u) (f.V *ᵥ v) ≤ w u v)
    (smaller : sub.kills W (b/4))
    (up : ∀ a d, r a d ≤ b →
      back.good (Sum.elim a 0) (Sum.elim d 0) →
      back.U *ᵥ (Sum.elim a 0) = 0 ∧ back.V *ᵥ (Sum.elim d 0) = 0) :
    (f.descend sub back).kills
      (fun u v => r (u ∘ Sum.inl) (v ∘ Sum.inl) + w (u ∘ Sum.inr) (v ∘ Sum.inr)) b := by
  intro u v hw hg
  dsimp only at hw
  rw [descend,good_then,good_reserve,good_then] at hg
  have hd := down _ _ (by exact (Nat.le_add_left _ _).trans hw) hg.1.1
  obtain ⟨hl,hr⟩ := smaller _ _ (by omega) hg.1.2
  have hg' := hg.2
  simp only [reserve,thenCheck,reserve_vec,← mulVec_mulVec,hl,hr] at hg'
  have hu := up _ _ ((Nat.le_add_right _ _).trans hw) hg'
  simpa only [descend,thenCheck,reserve,reserve_vec,← mulVec_mulVec,hl,hr] using hu

end Check
end UnitaryQFT.Product
