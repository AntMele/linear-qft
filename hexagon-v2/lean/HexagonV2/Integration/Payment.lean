import HexagonV2.Combinations.Law
import HexagonV2.Marks.Probability
import HexagonV2.Products.Factors

/-!
# Cancelling the marks used for the extra checks

The extra marks and the payment use independent bits. In the ideal
payment their contributions to the exponent cancel exactly. The finite
payment error can only decrease after multiplying by the probability of
the marks and by a phase of norm at most one.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT
open HexagonV2.Physical HexagonV2.Atoms HexagonV2.Factorial
open HexagonV2.Expansion HexagonV2.Transport HexagonV2.Arrange
open HexagonV2.Lookup HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open UnitaryQFT.Preprocessing.Wired.Multiplicity (degree)
open scoped Classical

variable {p q t g m D u a c n h k r e : ℕ}

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 950000

theorem marked_payment {A : Type} [Fintype A] [Reg A] (m v : A) (c : ℂ)
    (n w d : ℕ) :
    avg (fun z : A × Pay.Coins n =>
      if Fits m v z.1 ∧ Pay.accept w d z.2 = true then c else 0) =
      c / 2^price m * Pay.payment n w d := by
  let f (z : A) := if Fits m v z then c else 0
  let r (z : Pay.Coins n) := if Pay.accept w d z then (1:ℂ) else 0
  have he (z : A × Pay.Coins n) :
      (if Fits m v z.1 ∧ Pay.accept w d z.2 = true then c else 0) = f z.1 * r z.2 := by
    by_cases h : Fits m v z.1 <;> simp [h,f,r]
  simp_rw [he]
  rw [avg_product f r,show avg f = c/2^price m from Marks.weighted m v c]
  rfl

theorem cancel_marks (c : ℂ) (w j d : ℕ) :
    c / 2^j * Pay.ideal (w+j) d = c * Pay.ideal w d := by
  rw [Pay.ideal,Pay.ideal,pow_add]
  field_simp

theorem payment_bound {c : ℂ} (hc : ‖c‖ ≤ 1) (n : ℕ) {w j d : ℕ}
    (hwd : w+j+3 ≤ d) :
    ‖c / 2^j * Pay.payment n (w+j) d - c * Pay.ideal w d‖ ≤ 1/(2:ℝ)^n := by
  have h : ‖c / 2^j‖ ≤ 1 := by
    rw [norm_div,norm_pow,Complex.norm_ofNat]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans hc
  rw [← cancel_marks c w j d,← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (Pay.error n hwd)

theorem omission_bound {c : ℂ} (hc : ‖c‖ ≤ 1) {n w d : ℕ} (hwd : w+3+n ≤ d) :
    ‖0 - c * Pay.ideal w d‖ ≤ 1/(2:ℝ)^n := by
  rw [zero_sub,norm_neg,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (Pay.small hwd)

variable (T : HexagonV2.Degrees.Sampler m p a)
  (R : Replicator m n p k c)
  (K : Checker n p (2^h) r)
  (L : BatchReader n h k (D+2) u e)

theorem effect_average (t : ℕ) (α β : Correction.Data q g)
    (y : Transport.Degrees m p) (z : Trial n h p) :
    avg (effect T R K L t α β y z) =
      if good R t D α β y z ∧ within q D k u (book R y z) then
        dots q t g D (book R y z) / 2^price (extraMask R K L q y z) *
          Pay.payment (8*2^p) (fullCost T R K L q y z) (due q (book R y z))
      else 0 := by
  unfold effect
  by_cases hg : good R t D α β y z ∧ within q D k u (book R y z)
  · simp only [hg.1,hg.2,true_and,if_true]
    exact marked_payment (extraMask R K L q y z) (extraTarget R K L q y z)
      (dots q t g D (book R y z)) (8*2^p) (fullCost T R K L q y z) (due q (book R y z))
  · simp only [← and_assoc, hg, false_and, if_false]
    simp [avg]

end HexagonV2.Ports
