import HexagonV2.Correction.Block
import HexagonV2.Correction.Normalize

/-!
# Accuracy of the overlapping-word circuit in the ideal model

We include the truncation of the correction series, the cut on offset
frequencies, the dyadic rounding of the scalar and one amplification
step. The short QFTs and the coherent choice of monomials are ideal
here. Their realization by elementary gates is a separate question.
-/

noncomputable section
namespace HexagonV2.Correction
open HexagonV2.Overlap LinearQFT UnitaryQFT UnitaryQFT.Taylor Finset Matrix
open scoped Real ComplexConjugate Matrix.Norms.L2Operator

variable {q r g : ℕ}

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 600000
attribute [local instance] seqDec

variable {t l p d k : ℕ}

def initAll (q r g d p : ℕ) :=
  withPhaseRegister (start q r g d) (2^(p+1))

def unitary (q r g d p : ℕ) :=
  normalizedCircuit (start q r g d) (onePass q r g d) p
    (acceptance p (Overlap.scalar (2^q) g (2^r)))

def discardAll (q r g d p : ℕ) :=
  (readRight (Work q r g d) (Fin (2^(p+1)))).seq (forget q r g d)

theorem scalar_ok (ht : 96*l ≤ t) (hg : g ≤ 2^l) :
    Overlap.scalar (2^(t*8)) g (2^(t*7)) ∈ Set.Icc (1/2:ℝ) 1 := by
  have hh : g ≤ (2^t)^5 := by
    refine hg.trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simpa only [pow_mul] using eighths (2^t) g hh

theorem error_rate (hk : 2*k+8 ≤ p) :
    40/(2:ℝ)^p ≤ (1/2^k/2)^2 := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
  rw [pow_add,mul_comm 2 k,pow_mul] at h
  field_simp
  nlinarith [sq_nonneg ((2:ℝ)^k)]

/-- The same initialization is used at the input and the output, so the
first inequality controls the relative phase and all auxiliary registers. -/
theorem accuracy (hl : 1 ≤ l) (ht : 96*l ≤ t) (hg : g ≤ 2^l)
    (hd : p+1 ≤ 90*l*(d+1)) (hk : 2*k+8 ≤ p) :
    let q := t*8
    let r := t*7
    let J := initAll q r g d p
    let U := unitary q r g d p
    let F := fourier ((2^q)^(g+1))
    let D := discardAll q r g d p
    IsIso J ∧ IsIso U ∧ Discards J D ∧
    ‖U * J - J * F‖ ≤ 1/(2:ℝ)^k/2 ∧
    Process.diamond ((Process.single (U * J)).seq D) (Process.single F) ≤ 1/(2:ℝ)^k := by
  let q := t*8
  let r := t*7
  have hq : r + 96*l ≤ q := by unfold r q; omega
  have hs := start_iso hl hg hq d
  have ho := onePass_iso q r g d
  have hF := fourier_iso ((2^q)^(g+1))
  have hN : 0 < (2:ℕ)^(p+1) := by positivity
  have hJ : IsIso (initAll q r g d p) := withPhaseRegister_iso hs hN
  have hU : IsIso (unitary q r g d p) := normalized_iso hs ho _ _
  have hD : Discards (initAll q r g d p) (discardAll q r g d p) :=
    (start_discards hl hg hq d).append (flat_len hN)
  have he := normalized_joint hs ho hF (scalar_ok ht hg) (onePass_error hl hg hq hd)
  have hb := le_of_sq_le_sq (he.trans (error_rate hk)) (by positivity)
  refine ⟨hJ,hU,hD,hb,?_⟩
  exact (hD.diamond hJ hU hF hb).trans (le_of_eq (by ring))

theorem prescribed_degree (p : ℕ) (hl : 1 ≤ l) :
    p + 1 ≤ 90*l*(p/(40*l)+1) := by
  have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < 40*l)).mp
    (Nat.lt_succ_self (p/(40*l)))
  rw [mul_comm] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))

end HexagonV2.Correction
