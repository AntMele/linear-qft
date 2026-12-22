import HexagonV2.Mean.Mix

/-!
# Reducing the physical upper bound to the nonconstant terms

Three common random bits implement the factor seven eighths. The
operator-norm estimate only needs a scalar estimate for the other
one eighth of the choices.
-/

noncomputable section
namespace HexagonV2.Mean
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t : ℕ} {η ε : ℝ}
open HexagonV2.Simulation HexagonV2.Correction
open scoped ComplexConjugate
open UnitaryQFT.Preprocessing.Wired.Sampling


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


open HexagonV2.Frame HexagonV2.Arrange

def represents (q t g : ℕ) (P Q : Data q g × B → ℂ) (δ : ℝ) : Prop :=
  ∀ (x y : Data q g), allowed (2^t) x.2 → valid (2^t) y.2 →
    ‖avg (fun z => P (x,z) * Q (y,z)) - 7*(turn (Overlap.residual x y)-1)‖ ≤ δ

omit [DecidableEq B] in
theorem paired_error {P Q : Data q g × B → ℂ} (h : represents q t g P Q η) :
    accurate q t g (paired P) (paired Q) η := by
  intro x y ha hb
  rw [paired_avg,show ∀ z w : ℂ, (7+z)/8-7/8*w=(z-7*(w-1))/8 from fun z w => by ring,
    norm_div,Complex.norm_ofNat]
  exact (div_le_self (norm_nonneg _) (by norm_num)).trans (h x y ha hb)

def Costs (q t g a b : ℕ) (η : ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (_ : Reg B)
    (P Q : Data q g × B → ℂ), Circuit.width B ≤ a ∧
    Diag P a b ∧ Diag Q a b ∧ represents q t g P Q η

def mixRate (k c : ℕ) := 40000*(k+c+4)

theorem mix_cost (k c : ℕ) (hn : 0 < l) (hw : n ≤ (2+c)*2^l) :
    mixG k n (c*2^l) ≤ mixRate k c*2^l ∧ mixD k n (c*2^l) (c*l) ≤ mixRate k c*l ∧
    c*2^l+3 ≤ mixRate k c*2^l := by
  have hp := Nat.le_mul_of_pos_right k (by positivity : 0 < 2^l)
  have he := Nat.le_mul_of_pos_right k hn
  have hz : 1 ≤ 2^l := Nat.one_le_pow _ _ (by decide)
  have hu : Boost.Limits (2^l) l :=
    ⟨by positivity,hn,Nat.pow_le_pow_right (by decide) (by omega)⟩
  have hd := hu.clog (c:=2+c+c) (m:=n+c*2^l) (by rw [add_mul]; omega)
  unfold mixG mixD mixRate
  ring_nf at hp he hw hd ⊢
  omega

theorem to_tests (hc : Computes branch k k) (hn : 0 < l) (hs : q*(g+1)=2^l)
    (hp : Costs q t g (c*2^l) (c*l) η) :
    Tests q t g (mixRate k c*2^l) (mixRate k c*l) η := by
  obtain ⟨B,hf,he,hr,P,Q,hw,ha,hb,hh⟩ := hp
  have hw' : Circuit.width (Data q g × B) ≤ (2+c)*2^l := by
    change Circuit.width ((Wide q (g+1) × Row q g) × B) ≤ _
    simp only [width_prod,wide_width,Row,width_array,Fintype.card_fin,width_word]
    rw [add_mul]
    ring_nf at hs ⊢; omega
  obtain ⟨h₁,h₂,h₃⟩ := mix_cost k c hn hw'
  refine ⟨B × Word 3,inferInstance,inferInstance,inferInstance,paired P,paired Q,?_,
    (ha.paired_test hc).mono h₁ h₂,(hb.paired_test hc).mono h₁ h₂,paired_error hh⟩
  rw [width_prod,width_word]; omega

def Nonconstant :=
  ∃ c l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l →
    Costs (eighth l*8) (eighth l*7) (overlapCount l)
      (c*2^l) (c*l) (1/2^(3*2^l))

theorem sufficient (h : Nonconstant) : Restores := by
  apply restoration
  obtain ⟨k,hk⟩ := Local.of_fun branch
  obtain ⟨c,l₀,hc⟩ := h
  refine ⟨mixRate k c,max l₀ 16,?_⟩
  intro l hl
  obtain ⟨hm,hu⟩ := max_le_iff.mp hl
  exact to_tests hk (by omega) (word_divides hu) (hc l hm)

end HexagonV2.Mean
