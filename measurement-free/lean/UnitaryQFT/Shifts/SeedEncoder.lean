import UnitaryQFT.Shifts.SeedDecoder
import UnitaryQFT.Phases.Encoder

/-!
A concrete systematic family for the probability statement in Appendix F.
We increase the distance of the Appendix J encoder by a fixed repetition
factor. We count the integer additions both for the encoder and for its
transpose, which the masking construction uses in the opposite direction.
-/

noncomputable section
namespace UnitaryQFT.Seed
open LinearQFT Subword Finset Matrix Batch
open scoped Classical

variable {k t : ℕ} {I J : Type} [Fintype I] [Fintype J]

def digits (x : Bits k) : Fin k → ℤ := fun i => if x i then 1 else 0

def oddBit (a : ℤ) := decide (¬ (2:ℤ) ∣ a)

def encode (A : Matrix J (Fin k) ℤ) (x : Bits k) : J → Bool :=
  fun i => oddBit ((A *ᵥ digits x) i)

theorem odd_sub (a b : ℤ) : (oddBit a ≠ oddBit b) ↔ ¬ (2:ℤ) ∣ a-b := by
  unfold oddBit
  by_cases ha : (2:ℤ) ∣ a <;> by_cases hb : (2:ℤ) ∣ b <;> simp [ha,hb] <;> omega

theorem distance_odd (A : Matrix J (Fin k) ℤ) (x y : Bits k) :
    distance (encode A x) (encode A y) = wt (A *ᵥ (digits x - digits y)) := by
  rw [mulVec_sub]
  simp only [distance, encode, odd_sub, wt, supp, pow_one, Pi.sub_apply]

theorem digits_distinct {x y : Bits k} (h : x ≠ y) : 0 < wt (digits x - digits y) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine card_pos.mpr ⟨i, ?_⟩
  rw [mem_supp, pow_one, Pi.sub_apply, ← odd_sub]
  cases hx : x i <;> cases hy : y i <;> simp [hx,hy,digits,oddBit] at *

def repeatRows (J : Type) [DecidableEq J] (t : ℕ) : Matrix (Fin t × J) J ℤ :=
  Matrix.of fun z i => if z.2 = i then 1 else 0

variable [DecidableEq J]

theorem repeat_cost (J : Type) [Fintype J] [DecidableEq J] (t : ℕ) :
    Both (repeatRows J t) (t * Fintype.card J) := by
  have he : wires (repeatRows J t) = t * Fintype.card J := by
    rw [wires, sum_comm]
    simp [repeatRows, apply_ite Int.natAbs]
  rw [← he]
  exact both_layer fun i j => by simp [repeatRows]; tauto

theorem repeat_weight (x : J → ℤ) (t : ℕ) :
    wt (repeatRows J t *ᵥ x) = t * wt x := by
  have he : supp 1 (repeatRows J t *ᵥ x) = (univ : Finset (Fin t)) ×ˢ supp 1 x := by
    ext z
    simp [mulVec, dotProduct, repeatRows, ite_mul]
  rw [wt, he, card_product, card_univ, Fintype.card_fin]
  rfl

/-- Transmit the data unchanged followed by its repeated check bits. -/
def systematic (A : Matrix J (Fin k) ℤ) (t : ℕ) : Matrix (Fin k ⊕ Fin t × J) (Fin k) ℤ :=
  stack 1 (repeatRows J t * A)

theorem systematic_fst (A : Matrix J (Fin k) ℤ) (x : Bits k) (i : Fin k) :
    encode (systematic A t) x (.inl i) = x i := by
  change oddBit (((1 : Matrix (Fin k) (Fin k) ℤ) *ᵥ digits x) i) = _
  rw [one_mulVec]
  cases h : x i <;> simp [digits,h,oddBit]

theorem systematic_distance {A : Matrix J (Fin k) ℤ} {η : ℝ} (hd : Distance η A)
    (ht : 7 ≤ t * η) (x y : Bits k) (h : x ≠ y) :
    7*k ≤ distance (encode (systematic A t) x) (encode (systematic A t) y) := by
  rw [distance_odd, systematic]
  apply le_trans _ (wt_stack _ _ _).2
  rw [← mulVec_mulVec, repeat_weight]
  have hw := hd _ (digits_distinct h)
  rw [Fintype.card_fin] at hw
  have he := (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg k)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg t) :
      (t:ℝ) * η * k ≤ t * (wt (A *ᵥ (digits x - digits y)) : ℝ))
  exact_mod_cast he

omit [DecidableEq J] in
theorem systematic_family :
    ∃ C : ℕ, ∀ k : ℕ, 0 < k →
      ∃ (R : Type) (_ : Fintype R) (A : Matrix R (Fin k) ℤ),
        Fintype.card R ≤ C*k ∧ Both A (C*k) ∧
        ∀ x y, x ≠ y → 7*k ≤ distance (encode (stack (1 : Matrix (Fin k) (Fin k) ℤ) A) x) (encode (stack (1 : Matrix (Fin k) (Fin k) ℤ) A) y) := by
  obtain ⟨η,D,hη,ha⟩ := linear_encoder
  obtain ⟨t,ht⟩ := exists_nat_gt (7/η)
  have ht' : 7 ≤ t * η := ((div_lt_iff₀ hη).mp ht).le
  refine ⟨D + t*D, fun k hk => ?_⟩
  letI : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  obtain ⟨J,iJ,A,hj,hc,hd⟩ := ha (Fin k)
  rw [Fintype.card_fin] at hj hc
  refine ⟨Fin t × J, inferInstance, repeatRows J t * A, ?_, ?_, systematic_distance hd ht'⟩
  · rw [Fintype.card_prod, Fintype.card_fin, add_mul, mul_assoc]
    exact (Nat.mul_le_mul_left _ hj).trans (Nat.le_add_left _ _)
  · apply (hc.seq (repeat_cost J t)).mono
    rw [add_mul, mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) _

end UnitaryQFT.Seed
