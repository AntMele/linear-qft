import UnitaryQFT.Subword.Estimate
import LinearQFT.Fourier.Measurement

/-! The retained angle is the sum of the contributions of at most
w−1 lower input bits, with the contribution of the current bit supplied
by the Hadamard. All these angles use a common denominator 2^w. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT Finset Matrix Subword
open scoped Real

variable {p w : ℕ}

def low (x : Bits p) (j : ℕ) : Bool := if h : j < p then x ⟨j,h⟩ else false

def band (w j : ℕ) (x : Bits p) : Word w :=
  ∑ i ∈ Ico (j+1-w) j, if low x i then scaled w (j+1-i) 1 else 0

theorem single_angle (x : Word p) (j : Fin p) (i : ℕ)
    (hi : i ∈ Ico (j.val+1-w) j.val) :
    χ (if low (bitsEquiv p x) i then scaled w (j.val+1-i) 1 else 0) =
      turn ((↑(2^i * digit x.val i : ℕ) : ℝ) / (2:ℝ)^(j.val+1)) := by
  obtain ⟨hm,hn⟩ := mem_Ico.mp hi
  rw [low,dif_pos (hn.trans j.isLt),bitsEquiv_apply,bit,digit_if]
  split
  · rw [χ_scaled (by omega),χ_nat]
    push_cast
    rw [show (2:ℝ)^(j.val+1) = 2^i * 2^(j.val+1-i) by rw [← pow_add]; congr 1; omega]
    congr 1
    field_simp
  · simp [turn]

theorem band_angle (hw : 0 < w) (x : Word p) (j : Fin p) :
    χ (band w j.val (bitsEquiv p x)) =
      phase (Meter.lowAngle j.val (x.val % 2^j.val) - 2*omitted w x.val j.val 0) := by
  let f (i : ℕ) := 2^i * digit x.val i
  have he : x.val % 2^j.val =
      x.val % 2^(j.val+1-w) + ∑ i ∈ Ico (j.val+1-w) j.val, f i := by
    rw [← binary_prefix,← binary_prefix]
    exact (sum_range_add_sum_Ico f (by omega)).symm
  have hc : χ (band w j.val (bitsEquiv p x)) =
      χ ((∑ i ∈ Ico (j.val+1-w) j.val, f i : ℕ) : Word (j.val+1)) := by
    rw [band,χ_sum,Nat.cast_sum,χ_sum]
    refine prod_congr rfl fun i hi => ?_
    rw [single_angle x j i hi,χ_nat]
  rw [hc,χ_nat,turn,Meter.lowAngle,omitted,Nat.add_zero,he,Nat.cast_add]
  congr 1
  ring_nf

theorem retained (hw : 0 < w) (x : Word p) (j : Fin p) :
    keptPhase w x j = χ (band w j.val (bitsEquiv p x)) * (if bit x j then -1 else 1) := by
  rw [keptPhase,fullPhase,Fin.val_rev,Meter.high_phase x _ j.isLt,band_angle hw,
    sub_eq_add_neg,phase_add]
  ring

end UnitaryQFT.Readout
