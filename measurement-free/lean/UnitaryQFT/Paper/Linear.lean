import UnitaryQFT.Product.DigitLinear
import UnitaryQFT.Bounds.ControlledLower

/-! Gate count, workspace and error bounds in Theorem I.1.
The classical time to list the gates is a separate assertion. -/
noncomputable section
namespace UnitaryQFT
open LinearQFT LinearQFT.Circuit

theorem circuit_bounds : CircuitBounds :=
  Product.Cyclic.Fixed.bounds_of_local Product.Cyclic.Fixed.local_phases

/-- The same constant works for both transforms, all input sizes and
all positive target errors. Each circuit satisfies both error bounds. -/
theorem linear_gate_bound :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
      Both n ε (C * (n + precision ε)) (C * (precision ε + Nat.clog 2 (2*n))) := by
  obtain ⟨C,h,_⟩ := circuit_bounds
  exact ⟨C,h⟩

/-- Either transform requires at least n gates below unit diamond error. -/
theorem either_lower {n g a : ℕ} {ε : ℝ} (he : ε < 1)
    (h : Implements (qft n) ε g a ∨ Implements (ctrl (qft n)) ε g a) : n ≤ g := by
  rcases h with hU|hU
  · exact hU.lower he
  · obtain ⟨_,_,_,_,_,hW,_,_,hd⟩ := hU
    exact controlled_gate_lower hW.discrete (hd.trans_lt he)

/-- At error 2⁻ⁿ both gate counts are between n and Cn. -/
theorem optimal_exponential :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      Both n (1/(2:ℝ)^n) (C*n) (C*n) ∧
      ∀ g a : ℕ, (Implements (qft n) (1/(2:ℝ)^n) g a ∨
        Implements (ctrl (qft n)) (1/(2:ℝ)^n) g a) → n ≤ g := by
  obtain ⟨C,_,h⟩ := circuit_bounds
  refine ⟨C,fun n hn => ⟨h n hn,fun _ _ => either_lower ?_⟩⟩
  exact (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) hn.ne')

/-- The paragraph following Theorem I.1. The constant may depend on c,
but is independent of the number of input qubits. -/
theorem optimal_rate (c : ℝ) (hc : 0 < c) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      Both n ((2:ℝ)^(-(c*n))) (C*n) (C*n) ∧
      ∀ g a : ℕ, (Implements (qft n) ((2:ℝ)^(-(c*n))) g a ∨
        Implements (ctrl (qft n)) ((2:ℝ)^(-(c*n))) g a) → n ≤ g := by
  obtain ⟨D,h⟩ := linear_gate_bound
  refine ⟨D * (1 + ⌈c⌉₊),fun n hn => ?_⟩
  let ε := (2:ℝ)^(-(c*n))
  have he : ε < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (by positivity))
  refine ⟨?_,fun _ _ => either_lower he⟩
  have hm : precision ε ≤ ⌈c⌉₊ * n := by
    unfold precision ε
    rw [Real.rpow_neg (by norm_num),one_div,inv_inv,Real.logb_rpow (by norm_num)
      (by norm_num),Nat.ceil_le,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg n)
  have hg : D * (n + precision ε) ≤ D * (1 + ⌈c⌉₊) * n := by
    rw [mul_assoc,add_mul,one_mul]
    exact Nat.mul_le_mul_left D (Nat.add_le_add_left hm _)
  have hw : D * (precision ε + Nat.clog 2 (2*n)) ≤ D * (1 + ⌈c⌉₊) * n := by
    apply le_trans _ hg
    apply Nat.mul_le_mul_left
    rw [add_comm n]
    exact (bit_range hn _).2
  obtain ⟨hu,hv⟩ := h n hn ε (by unfold ε; positivity)
  exact ⟨hu.mono hg hw,hv.mono hg hw⟩

end UnitaryQFT
