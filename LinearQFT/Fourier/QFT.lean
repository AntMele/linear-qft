import LinearQFT.Fourier.Character

/-! The normalized positive-sign quantum Fourier transform and its channel. -/

noncomputable section
namespace LinearQFT
open Matrix Finset
open scoped ComplexConjugate Real

/-- Each column has 2^p terms of modulus 1/√(2^p). -/
def sc (p : ℕ) : ℂ := ↑((Real.sqrt ((2:ℝ)^p))⁻¹)

@[simp] theorem conj_sc (p : ℕ) : conj (sc p) = sc p := by simp [sc]
@[simp] theorem sc_zero : sc 0 = 1 := by simp [sc]

theorem sc_sq (p : ℕ) : sc p ^ 2 = ((2:ℂ)^p)⁻¹ := by
  rw [sc, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by positivity)]
  push_cast
  rfl

theorem sc_mul (p : ℕ) : sc p * sc p = ((2:ℂ)^p)⁻¹ := by rw [← sq, sc_sq]
theorem norm_sc_sq (p : ℕ) : ‖sc p‖ ^ 2 = ((2:ℝ)^p)⁻¹ := by
  rw [← norm_pow, sc_sq, norm_inv, norm_pow]
  norm_num

theorem sc_add (p q : ℕ) : sc (p+q) = sc p * sc q := by
  simp only [sc, pow_add, Real.sqrt_mul (by positivity : 0 ≤ (2:ℝ)^p),
    mul_inv, Complex.ofReal_mul]

def qft (p : ℕ) : Sq (Word p) := of fun y x => sc p * χ (x * y)
def fourierChannel (p : ℕ) : Process (Word p) (Word p) := Process.single (qft p)

variable {p : ℕ}

theorem qft_apply (y x : Word p) : qft p y x = sc p * χ (x * y) := rfl
theorem qft_formula (y x : Word p) :
    qft p y x = sc p * turn ((x.val : ℝ) * y.val / (2:ℝ)^p) := by
  rw [qft_apply, ← Nat.cast_mul, ← χ_nat, Nat.cast_mul,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem norm_qft_sq (y x : Word p) : ‖qft p y x‖ ^ 2 = ((2:ℝ)^p)⁻¹ := by
  rw [qft_apply, norm_mul, norm_χ, mul_one, norm_sc_sq]

theorem qft_gram (p : ℕ) : (qft p)ᴴ * qft p = 1 := by
  ext i j
  have hc (k : Word p) :
      conj (sc p * χ (i*k)) * (sc p * χ (j*k)) =
        ((2:ℂ)^p)⁻¹ * χ ((j-i)*k) := by
    rw [map_mul, conj_sc, sub_mul, χ_sub, ← sc_mul]
    ring
  simp only [Matrix.mul_apply, conjTranspose_apply, qft_apply, Complex.star_def,
    hc, ← Finset.mul_sum, χ_orth, sub_eq_zero, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem qft_cogram (p : ℕ) : qft p * (qft p)ᴴ = 1 :=
  Matrix.mul_eq_one_comm.mp (qft_gram p)

theorem qft_iso (p : ℕ) : IsIso (qft p) := isIso_gram _ (qft_gram _)
theorem iqft_iso (p : ℕ) : IsIso (qft p)ᴴ := by
  apply isIso_gram
  rw [conjTranspose_conjTranspose, qft_cogram]

theorem fourier_tp (p : ℕ) : (fourierChannel p).TP := Process.TP.single (qft_iso _)

def basis {A : Type} [DecidableEq A] (i : A) : Ket A := Pi.single i 1

@[simp] theorem basis_apply {A : Type} [DecidableEq A] (i j : A) :
    basis i j = if j = i then 1 else 0 := by simp [basis, Pi.single_apply]

@[simp] theorem len_basis {A : Type} [DecidableEq A] [Fintype A] (i : A) :
    len (basis i) = 1 := by
  have h : len (basis i) ^ 2 = 1 := by simp [len_sq, apply_ite norm]
  nlinarith [len_nonneg (basis i)]

theorem mul_basis {A B : Type} [DecidableEq A] [Fintype A]
    (U : Op A B) (i : A) : U *ᵥ basis i = fun j => U j i := by
  funext j
  simp [mulVec, dotProduct, mul_ite]

def plus (p : ℕ) : Ket (Word p) := fun _ => sc p

theorem qft_zero (p : ℕ) : qft p *ᵥ basis 0 = plus p := by
  rw [mul_basis]
  funext j
  simp [qft_apply, plus]

@[simp] theorem len_plus (p : ℕ) : len (plus p) = 1 := by
  rw [← qft_zero, qft_iso, len_basis]

end LinearQFT
