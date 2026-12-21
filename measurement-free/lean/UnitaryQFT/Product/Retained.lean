import UnitaryQFT.Product.Shear

/-! The retained-label estimate in Appendix H.  Here b is the smaller
degree, a the number R+1 of cyclic positions charged to a summand, h
the constant in the single-check estimate and t the input budget. -/
noncomputable section
namespace UnitaryQFT.Product.Shear
open Matrix

private theorem left_estimate {q x z r b a h : ℕ} (hb : 0 < b)
    (hh : 16*a*h ≤ b) (h₁ : b^2 * x + b*q ≤ h*z) (h₂ : r ≤ a*(q + 4*b*x)) :
    4*r ≤ z := by
  apply Nat.le_of_mul_le_mul_left _ hb
  calc
    _ ≤ b*(4*(a*(q+4*b*x))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₂)
    _ ≤ 16*a*(b^2*x+b*q) := by nlinarith [Nat.zero_le (a*b*q)]
    _ ≤ 16*a*(h*z) := Nat.mul_le_mul_left _ h₁
    _ ≤ b*z := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hh

private theorem right_estimate {q x z b h : ℕ} (hb : 0 < b)
    (hh : 4*h ≤ b) (h₁ : b^2 * x + b*q ≤ h*z) : 4*q ≤ z := by
  apply Nat.le_of_mul_le_mul_left _ hb
  nlinarith [Nat.mul_le_mul_right z hh]

private theorem expanded {x q z r t a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ht : x + q + z ≤ t) (h : r ≤ a*(q+4*b*z)) :
    z + r + x ≤ (1+4*b*a)*t := by
  have hq := Nat.mul_le_mul_right q (show a ≤ 4*b*a by nlinarith)
  have he := Nat.mul_le_mul_left (1+4*b*a) ht
  nlinarith [Nat.zero_le (b*a*x)]

variable {M : ℕ} {R K : Type} [Fintype R] [Fintype K]
  (w : Grid M R → ℕ) (W : Grid M K → ℕ)

/-- Expansion estimate for one sparse check, with no assumption on
which of the two label types it tests. -/
def singleBound (D : Matrix R R (ZMod M)) (F : Matrix R K (ZMod M)) (b h t : ℕ) : Prop :=
  ∀ x q z, w x + W q + w z ≤ t → D *ᵥ x + F *ᵥ q + z = 0 →
    b^2*w x + b*W q ≤ h*w z

def total (u v : Grid M (Triple K R)) :=
  (w (x u) + W (q u) + w (z u)) + (w (x v) + W (q v) + w (z v))

variable [DecidableEq R] [DecidableEq K]
  {A B : Matrix R K (ZMod M)} {D : Matrix R R (ZMod M)} {a b h t : ℕ}

theorem retained (ha : 0 < a) (hb : 0 < b) (hh : 16*a*h ≤ b)
    (neg : ∀ x, w (-x) = w x)
    (first : singleBound w W D B b h ((1+4*b*a)*t))
    (second : singleBound w W Dᵀ A b h ((1+4*b*a)*t))
    (plus : ∀ q x, W (q + Aᵀ *ᵥ x) ≤ a*(W q + 4*b*w x))
    (minus : ∀ q z, W (q - Bᵀ *ᵥ z) ≤ a*(W q + 4*b*w z))
    (u v : Grid M (Triple K R)) (ht : total w W u v ≤ t)
    (good : (pair A B D).good u v) :
    4 * (W ((pair A B D).U *ᵥ u) + W ((pair A B D).V *ᵥ v)) ≤ w (z u) + w (x v) := by
  rw [left,right]
  rw [checked] at good
  unfold total at ht
  have h₁ := first _ _ _ ((show w (x u) + W (q u) + w (z u) ≤ t by omega).trans
    (Nat.le_mul_of_pos_left _ (by omega))) good.1
  have h₂ := second (z v) (q v - Bᵀ *ᵥ z v) (-x v) (by
    rw [neg]
    exact expanded ha hb (by omega) (minus _ _)) good.2
  rw [neg] at h₂
  rw [mul_add]
  exact Nat.add_le_add (left_estimate hb hh h₁ (plus _ _))
    (right_estimate hb (by nlinarith) h₂)

/-- Once the outside groups supplied by the recursive call are zero,
the second check forces both labels on the reserved group to vanish. -/
theorem recover (zero : w 0 = 0) (faithful : ∀ x, W x = 0 → x = 0)
    (bound : ∀ u v, total w W u v ≤ t → (pair A B D).good u v →
      4 * (W ((pair A B D).U *ᵥ u) + W ((pair A B D).V *ᵥ v)) ≤ w (z u) + w (x v))
    (u v : Grid M K) (hw : W u + W v ≤ t)
    (good : (pair A B D).good (Sum.elim u 0) (Sum.elim v 0)) :
    (pair A B D).U *ᵥ (Sum.elim u 0) = 0 ∧ (pair A B D).V *ᵥ (Sum.elim v 0) = 0 := by
  have hx (u : Grid M K) : x (R := R) (Sum.elim u 0) = 0 := rfl
  have hz (u : Grid M K) : z (R := R) (Sum.elim u 0) = 0 := rfl
  have h := bound _ _ (by
    simp only [total,hx,hz,zero,zero_add,add_zero]
    exact hw) good
  rw [hz,hx,zero] at h
  exact ⟨faithful _ (by omega),faithful _ (by omega)⟩

end UnitaryQFT.Product.Shear
