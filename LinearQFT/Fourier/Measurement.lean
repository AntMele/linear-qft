import LinearQFT.Fourier.Digits
import LinearQFT.Quantum.Registers

/-!
Section II. A fixed sequence of the adaptive single-qubit outcomes gives
exactly one row of the inverse QFT. This is an equality of bras and therefore
also applies with unmeasured, potentially entangled registers.
-/

noncomputable section
namespace LinearQFT
open Matrix Finset
open scoped Real ComplexConjugate

def hadamard : Sq Bool := of fun t x => if t && x then -sc 1 else sc 1
def phaseGate (θ : ℝ) : Sq Bool := diagonal fun x => if x then phase θ else 1

theorem hadamard_iso : IsIso hadamard := by
  apply isIso_gram
  ext i j
  cases i <;> cases j <;>
    norm_num [Matrix.mul_apply, hadamard, sc_mul]

theorem phaseGate_iso (θ : ℝ) : IsIso (phaseGate θ) := by
  apply diagonal_iso
  intro i
  cases i <;> simp

namespace Meter
variable {p : ℕ}

def lowAngle (k r : ℕ) : ℝ := 2 * π * (r / (2:ℝ)^(k+1))

/-- The gate depends only on the already observed bits. The Boolean t selects
the output row of the computational measurement. -/
def readBit (k r : ℕ) (t x : Bool) : ℂ :=
  (hadamard * phaseGate (-lowAngle k r)) t x

theorem high_phase (t : Word p) (k : ℕ) (h : k < p) :
    χ (t * 2^(p-(k+1))) =
      phase (lowAngle k (t.val % 2^k)) * (if bit t k then -1 else 1) := by
  rw [χ_high_bit t k h, mod_digit, turn]
  have he : 2 * π * (↑(t.val % 2^k + 2^k * digit t.val k : ℕ) / (2:ℝ)^(k+1)) =
      lowAngle k (t.val % 2^k) + π * (digit t.val k : ℝ) := by
    unfold lowAngle
    push_cast
    rw [pow_succ]
    field_simp
  rw [he, phase_add, digit_if, bit]
  split <;> simp [phase, Complex.exp_pi_mul_I]

theorem local_bra (t x : Word p) (k : Fin p) :
    readBit k (t.val % 2^k.val) (bit t k) (bit x k.rev) =
      sc 1 * conj (if bit x k.rev then χ (t * 2^k.rev.val) else 1) := by
  rw [readBit, phaseGate, mul_diagonal, Fin.val_rev, high_phase _ _ k.isLt]
  simp only [hadamard, of_apply, phase_neg]
  cases bit x (p-(k.val+1)) <;> cases bit t k <;> simp

def adaptiveBra (t x : Word p) : ℂ :=
  ∏ k : Fin p, readBit k (t.val % 2^k.val) (bit t k) (bit x k.rev)

theorem adaptive_eq (t x : Word p) : adaptiveBra t x = (qft p)ᴴ t x := by
  let f : Fin p → ℂ := fun i => if bit x i then χ (t * 2^i.val) else 1
  have h : (∏ k : Fin p, f k.rev) = χ (t * x) := by
    have hh := gradient t x
    rw [ZMod.natCast_zmod_val] at hh
    rw [hh]
    exact Equiv.prod_comp Fin.revPerm f
  simp only [adaptiveBra, local_bra, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, ← map_prod, ← sc_digits, conjTranspose_apply, qft_apply,
    Complex.star_def, map_mul, conj_sc]
  rw [show (∏ k : Fin p, if bit x k.rev then χ (t * 2^k.rev.val) else 1) =
    χ (t*x) from h]

def instrument (p : ℕ) : Process (Word p) Unit :=
  ⟨Word p, fun t => of fun _ x => adaptiveBra t x⟩

theorem tp (p : ℕ) : (instrument p).TP := by
  intro x
  have h := congrArg (· ^ 2) (iqft_iso p x)
  dsimp only at h
  rw [len_sq] at h
  convert h using 1
  apply sum_congr rfl
  intro i _
  simp [len_sq, instrument, mulVec, dotProduct, adaptive_eq]

end Meter
end LinearQFT
