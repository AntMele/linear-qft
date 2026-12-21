import UnitaryQFT.Synthesis.InverseLayer
import UnitaryQFT.Synthesis.FullGradient
import UnitaryQFT.Circuit.Padding

/-! A quadratic circuit for the full transform with linear work space.
We use all p diagonals and prepare a single p-bit gradient register.
The only error comes from preparing and unpreparing this register. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT LinearQFT.Circuit Matrix Subword Scalar

/-- At width p every omitted numerator is zero. -/
theorem truncated_full (p : ℕ) : truncated p p = qft p := by
  ext x y
  rw [truncated, Matrix.of_apply, fourier_product]
  have he : keptPhase p y = fullPhase y := by
    funext j
    simp [keptPhase, omitted, Nat.sub_eq_zero_of_le j.isLt, Nat.mod_one]
  rw [he]

private theorem gradient_error (p : ℕ) :
    2 * (p * (1/(2:ℝ)^(2*p+2))) ≤ 1 / (2:ℝ)^p := by
  have hh : (p:ℝ) ≤ 2^p := by exact_mod_cast (Nat.lt_two_pow_self (n := p)).le
  rw [pow_add,mul_comm 2 p,pow_mul]
  field_simp
  nlinarith

/-- The circuit acts on p input qubits, at most 100p work qubits and
at most 100p clean scratch qubits. The estimate includes bit reversal
as a wire permutation in the output layout. -/
theorem full_transform {p : ℕ} (h : 1 ≤ p) :
    ∃ w ≤ 100*p, Realized (qft p) (0 : Word w) ((15000000*p)*p) (100*p) (1/(2:ℝ)^p) := by
  let l := 2*p+2
  obtain ⟨W,hW,he⟩ := full_gradient (le_refl p)
  obtain ⟨V,hV,hv⟩ := reuse_gradient (forward_iso p h) hW he l
  have hf : Realized (forward p p) ((0 : Word p), (0 : Word (work l)))
      ((15000000*p)*p) (100*p) (1/(2:ℝ)^p) := by
    refine ⟨V,routed (hV.mono ?_ ?_),hv.mono (gradient_error p)⟩
    · unfold gates l
      nlinarith only [Nat.le_mul_of_pos_left p h]
    · unfold clean l
      omega
  obtain ⟨e,he,hz⟩ := word_wiring (Word p × Word (work l))
  rw [zeros_prod,zeros_word,zeros_word] at hz
  have ht := (hf.wire (reverse_wire p) (word_wire p)).work he hz
  rw [← truncated_eq p h, truncated_full] at ht
  refine ⟨_,?_,ht⟩
  rw [width_prod,width_word,width_word]
  unfold work l
  omega

end UnitaryQFT.Readout
