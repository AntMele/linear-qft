import HexagonV2.Atoms.Terms

/-!
# Factoring out the common scalar

Each label includes one digit of the approximation to π/4. The
remaining part is a signed bit product with a dyadic coefficient.
Bounding this part before summing the labels leaves enough decay for
the common Taylor cutoff.
-/

noncomputable section
namespace HexagonV2.Atoms
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Correction
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D : ℕ}

theorem cost_bound (hqt : t+128*p ≤ q) {i : ℕ} {d : Item p}
    (h : legal q t g D i d) : 128*p - 3 ≤ cost q d := by
  obtain ⟨_,_,hl,hr⟩ := h
  unfold cost
  cases h₁ : hi d <;> cases h₂ : neg d <;>
    simp only [shift, h₁, h₂, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, if_true, if_false] at hl hr ⊢ <;> omega

theorem cost_lower (hqt : t+128*p ≤ q) {i : ℕ} {d : Item p}
    (h : legal q t g D i d) : 100*p ≤ cost q d := by
  have hh := cost_bound hqt h
  omega

theorem item_card (p : ℕ) : Fintype.card (Item p) = 2^(3*p+2) := by
  simp only [Item, Fintype.card_prod, Fintype.card_bool, Word, ZMod.card]
  rw [show 3*p+2 = (1+1)+(p+(p+p)) by omega]
  simp only [pow_add, pow_one]

def amplitude (x y : Data q g) (d : Item p) : ℂ :=
  if lowTest x d = true ∧ highTest y d = true then sign d / 2^cost q d else 0

def part (t D i : ℕ) (x y : Data q g) (d : Item p) : ℂ :=
  if legal q t g D i d then amplitude x y d else 0

def argument (p t D : ℕ) (x y : Data q g) (i : Fin m) : ℂ :=
  ∑ d : Item p, part t D i.val x y d

theorem sign_norm (d : Item p) : ‖sign d‖ = 1 := by unfold sign; split <;> simp

theorem part_bound (hqt : t+128*p ≤ q) (D i : ℕ) (x y : Data q g) (d : Item p) :
    ‖part t D i x y d‖ ≤ 1/(2:ℝ)^(100*p) := by
  unfold part
  split
  · rename_i h
    unfold amplitude
    split
    · rw [norm_div, sign_norm, norm_pow, Complex.norm_ofNat]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (cost_lower hqt h))
    · rw [norm_zero]; positivity
  · rw [norm_zero]; positivity

theorem small (hp : 16 ≤ p) (hqt : t+128*p ≤ q) (m D : ℕ) (x y : Data q g) :
    Grouped.Small p (argument (m:=m) p t D x y) := by
  intro i
  have h : ‖argument p t D x y i‖ ≤ (2:ℝ)^(3*p+2) / 2^(100*p) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum
      (fun d _ => part_bound hqt D i.val x y d)).trans ?_)
    rw [sum_const, card_univ, item_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one_div]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^(64*p))).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add,
    ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem term_sum (t D : ℕ) (x y : Data q g) (i : Fin m) :
    (∑ a : Label p, term t D x y i a) = Grouped.scale p * argument p t D x y i := by
  rw [Fintype.sum_prod_type, argument, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  have he (v : Word (p+5)) :
      term t D x y i (d,v) =
        (if Circle.digit v then (1:ℂ)/2^(v.val+1) else 0) * part t D i.val x y d := by
    by_cases h : legal q t g D i.val d
    · cases h₁ : lowTest x d <;> cases h₂ : highTest y d <;> cases h₃ : Circle.digit v <;>
        simp [term, selected, exponent, part, amplitude, h, h₁, h₂, h₃, pow_add]
      ring
    · simp [term, selected, part, h]
  simp_rw [he]
  rw [← sum_mul, Circle.weighted]
  rfl

end HexagonV2.Atoms
