import UnitaryQFT.Shifts.SeedGuarantee

/-!
Sign expansion in Appendix G. For one retained mask error term at each
bit the squared Fourier coefficients form an independent distribution.
The angles may vary arbitrarily with the bit and the fixed second input.
-/

noncomputable section
namespace UnitaryQFT.Seed
open LinearQFT Subword Finset
open scoped Real Classical

/-- The angle is half the omitted phase angle. -/
def signTerm (a : ℝ) (e x : Bool) : ℂ :=
  (if x then phase (-(2*a)) else 1) * (if e && x then -1 else 1)

def coefficient (a : ℝ) (e : Bool) : ℂ :=
  (if e then 1 - phase (-(2*a)) else phase (-(2*a)) + 1) / 2

theorem single_mean (a : ℝ) (e : Bool) :
    (∑ x : Bool, signTerm a e x) / 2 = coefficient a e := by
  cases e <;> simp [signTerm, coefficient]
  ring

theorem coefficient_zero (a : ℝ) :
    ‖coefficient a false‖^2 = Real.cos a ^ 2 := half_phase_norm _

theorem coefficient_one (a : ℝ) :
    ‖coefficient a true‖^2 = Real.sin a ^ 2 := by
  change ‖(1 - phase (-(2*a)))/2‖^2 = _
  rw [norm_div, div_pow, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one,
    Complex.normSq_eq_norm_sq, norm_phase, one_mul, Complex.conj_re, phase_re,
    Real.cos_neg, Real.cos_two_mul]
  norm_num
  nlinarith [Real.sin_sq_add_cos_sq a]

def signLaw (a : ℝ) : Law Bool where
  mass b := ‖coefficient a b‖^2
  nonneg _ := sq_nonneg _
  total := by rw [Fintype.sum_bool, coefficient_one, coefficient_zero, Real.sin_sq_add_cos_sq]

theorem sign_small {a : ℝ} {w : ℕ} (h : |a| ≤ π / 2^w) :
    (signLaw a).mass true ≤ π^2 / 4^w := by
  change ‖coefficient a true‖^2 ≤ _
  rw [coefficient_one, ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans h) 2).trans_eq ?_
  rw [div_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

variable {I : Type} [Fintype I] [DecidableEq I]

def signAmplitude (a : I → ℝ) (e x : I → Bool) := ∏ i, signTerm (a i) (e i) (x i)
def fourierCoeff (a : I → ℝ) (e : I → Bool) := ∏ i, coefficient (a i) (e i)

theorem coefficient_mean (a : I → ℝ) (e : I → Bool) :
    (∑ x, signAmplitude a e x) / Fintype.card (I → Bool) = fourierCoeff a e := by
  rw [fourierCoeff]
  simp_rw [← single_mean]
  rw [prod_div_distrib, Fintype.prod_sum, prod_const, card_univ, Fintype.card_fun,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  rfl

theorem coefficient_law (a : I → ℝ) (e : I → Bool) :
    ‖fourierCoeff a e‖^2 = (independent (fun i => signLaw (a i))).mass e := by
  rw [fourierCoeff, norm_prod, ← prod_pow]
  rfl

/- Group the independent bits by planes, retaining their individual laws. -/
variable {m : ℕ}
abbrev Planes (I : Type) (m : ℕ) := Fin m → I → Bool

def laws (a : Fin m → I → ℝ) (j : Fin m) :=
  independent fun i => signLaw (a j i)

def amplitude (a : Fin m → I → ℝ) (e x : Planes I m) := ∏ j, signAmplitude (a j) (e j) (x j)

def coeff (a : Fin m → I → ℝ) (e : Planes I m) := ∏ j, fourierCoeff (a j) (e j)

theorem coeff_mean (a : Fin m → I → ℝ) (e : Planes I m) :
    (∑ x, amplitude a e x) / Fintype.card (Planes I m) = coeff a e := by
  rw [coeff]
  simp_rw [← coefficient_mean]
  rw [prod_div_distrib, Fintype.prod_sum, prod_const, card_univ,
    show Fintype.card (Planes I m) =
      Fintype.card (I → Bool) ^ Fintype.card (Fin m) from Fintype.card_fun, Nat.cast_pow]
  rfl

theorem coeff_law (a : Fin m → I → ℝ) (e : Planes I m) :
    ‖coeff a e‖^2 = (independent (laws a)).mass e := by
  simp only [coeff, norm_prod, ← prod_pow, coefficient_law]
  rfl

end UnitaryQFT.Seed
