import UnitaryQFT.Arithmetic.Boost

/-! Precision schedule for the autocorrelation circuit. The error
exponent doubles at each stage. The initial register also contains
two guard bits per stage to control the common scalar. -/
noncomputable section
namespace UnitaryQFT.Arithmetic
open Matrix LinearQFT LinearQFT.Circuit Finset Encoding Shifts
open scoped Matrix.Norms.L2Operator ComplexConjugate Real

variable {m n g : ℕ}

def digits (b i : ℕ) := 2^i+b+12
def rate (b i : ℕ) := 1 / (2:ℝ)^(2^i+b+6)
def loss (b i : ℕ) := (4:ℝ)^i / 2^b
def cost (b i : ℕ) := 15000006 * (b+13+i)^2 * 2^i

private theorem next (b i : ℕ) : 8*(rate b i)^2 ≤ rate b (i+1) := by
  unfold rate
  rw [div_pow,one_pow,← pow_mul,mul_one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show (8:ℝ) = 2^3 by norm_num,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  rw [pow_succ]
  omega

private theorem scalar (b i : ℕ) : 2*(2*rate b i+loss b i) ≤ loss b (i+1) := by
  have ha : 2*rate b i ≤ loss b i := by
    unfold rate loss
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = (2:ℝ)^(b+1) := by rw [pow_succ,mul_comm]
      _ ≤ (2:ℝ)^(2^i+b+6) := pow_le_pow_right₀ (by norm_num) (by have := Nat.two_pow_pos i; omega)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  unfold loss at *
  rw [pow_succ,mul_comm ((4:ℝ)^i),mul_div_assoc]
  linarith

private theorem step_cost (b i : ℕ) :
    2*cost b i+400*(digits b (i+1)+1) ≤ cost b (i+1) := by
  unfold cost digits
  rw [pow_succ (2:ℕ) i]
  have h := Nat.two_pow_pos i
  have hb := Nat.le_mul_of_pos_right b h
  have hi := Nat.zero_le (i*2^i)
  nlinarith only [h,hb,hi]

theorem stages (b i : ℕ) :
    Gradient (digits b i) (cost b i) (rate b i) (loss b i) := by
  induction i with
  | zero =>
    apply (initial (n:=digits b 0) (by unfold digits; omega)).mono
    · simp [cost,digits,show 1+b+12=b+13 by omega,pow_two,mul_assoc]
    · exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by unfold digits;omega))
    · unfold loss; positivity
  | succ i ih =>
    have hd : 8 / (2:ℝ)^(digits b i) ≤ rate b i := by
      unfold rate digits
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
        show (8:ℝ) = 2^3 by norm_num,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hw : digits b i ≤ digits b (i+1) := by unfold digits; rw [pow_succ]; omega
    exact (ih.boost hw hd).mono (step_cost b i) (next b i) (scalar b i)

theorem power_growth (d : ℕ) : (d+1)^2 * 2^d ≤ 100 * 3^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    by_cases h : d < 5
    · interval_cases d <;> decide
    rw [pow_succ (2:ℕ),pow_succ (3:ℕ)]
    have he : 2*(d+1+1)^2 ≤ 3*(d+1)^2 := by nlinarith
    nlinarith only [Nat.mul_le_mul_right (2^d) he,ih]

theorem short_gradient {b d n : ℕ} (hb : b = 2*d+2) (hn : n = digits b d) :
    ∃ (f : Word n → ℂ) (z : ℂ), Compiles (diagonal f) (340000000000 * 3^d) ∧
      1/2 ≤ ‖z‖ ∧ ∀ x, ‖f x - χ x * z‖ ≤ 1/(2:ℝ)^(2^d) := by
  subst n b
  obtain ⟨f,z,hf,_,hs,he⟩ := stages (2*d+2) d
  refine ⟨f,z,hf.mono ?_,?_,fun i => (he i).trans ?_⟩
  · have hb : (2*d+2+13+d)^2 ≤ 225*(d+1)^2 := by
      rw [show (225:ℕ) = 15^2 by decide, ← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    unfold cost
    nlinarith only [Nat.mul_le_mul_right (2^d) hb, power_growth d,
      Nat.zero_le (3^d)]
  · have hl : loss (2*d+2) d = 1/4 := by
      unfold loss
      rw [pow_add,pow_mul,show (2:ℝ)^2=4 by norm_num]
      field_simp
    rw [hl,norm_sub_rev] at hs
    have := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at this
    linarith
  · unfold rate
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

end UnitaryQFT.Arithmetic
