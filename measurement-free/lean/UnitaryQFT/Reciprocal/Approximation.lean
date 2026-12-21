import UnitaryQFT.Reciprocal.Error

/-! The truncation and the rounding error are both charged before the circuit is normalized. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Reciprocal

open Digits Inverse Calibration Recenter
open scoped Classical
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}

noncomputable def approximation (t : Digits.Data) (s p K m : ℕ) :=
  1 + ∑ i ∈ range K, batch t s p K m (i+1)

theorem loss_small (h : Valid t s p) (hp : 0 < p) (hm : m ≤ 2^p) :
    ‖t.rows.loss s p t.arg‖ < 1 ∧ m * ‖t.rows.loss s p t.arg‖ ≤ 1 / 2^p := by
  constructor
  · exact (loss_bound h).trans_lt (div_lt_self (by norm_num)
      (one_lt_pow₀ (by norm_num) (by omega)))
  · have hm' : (m:ℝ) ≤ 2^p := by exact_mod_cast hm
    apply (mul_le_mul hm' (loss_bound h) (by positivity) (by positivity)).trans
    rw [mul_two,pow_add]
    exact le_of_eq (by field_simp)

private theorem triangle (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

theorem truncation (h : Valid t s p) (hp : 0 < p) (hK : 2^p ≤ p*K) (hm : m ≤ 2^p) :
    ‖1 / (1 - t.rows.loss s p t.arg)^m - approximation t s p K m‖ ≤
      ((K:ℝ)+1) / 2^(2^p) := by
  let δ := t.rows.loss s p t.arg
  obtain ⟨hl,hh⟩ := loss_small h hp hm
  calc
    _ ≤ ‖1/(1-δ)^m - ∑ i ∈ range (K+1), Inverse.term m δ i‖ +
      ‖(∑ i ∈ range (K+1), Inverse.term m δ i) - approximation t s p K m‖ :=
      triangle _ _ _
    _ ≤ 1 / 2^(2^p) + ∑ _i ∈ range K, (1:ℝ)/2^(2^p) := by
      apply add_le_add (Inverse.inverse_tail_dyadic hl hp hK hh)
      have hz : Inverse.term m δ 0 = 1 := by simp [Inverse.term_eq]
      rw [sum_range_succ',hz,approximation,add_comm _ (1:ℂ),add_sub_add_left_eq_sub,←sum_sub_distrib]
      exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => batch_bound h hp hK hm (i+1))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];ring

theorem calibrated {f : Poly s} (ht : Recenter.Implements t.rows t.arg f d p) (hs : s ≤ p)
    (hp : 0 < p) (hK : 2^p ≤ p*K) (hm : m ≤ 2^p) :
    ‖1/(Calibration.eval f d)^m - approximation t s p K m‖ ≤
      (12*(m:ℝ)+K+1)/2^(2^p) := by
  apply (triangle _ (1/(1-t.rows.loss s p t.arg)^m) _).trans
  apply (add_le_add (ht.powers m hm) (truncation (valid ht hs) hp hK hm)).trans
  exact le_of_eq (by ring)

end Reciprocal

end UnitaryQFT.Preprocessing.Wired
