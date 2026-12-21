import UnitaryQFT.Calibration.Cutoffs

/-! Amplify the scaled overlap exactly. No rounded substitute for the
overlap occurs in the polynomial or in the physical zero block. -/
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT Exact Finset
open scoped ComplexConjugate

variable {s n d m k : ℕ}

open Twirl LinearQFT.Circuit

def amplified (a : Poly s) (d : ℕ) :=
  linear (3 * 2^(d+d)) (-4) a (product (product a (reflect a)) a)

def triple (d : ℕ) := d+d+d

theorem amplified_eval (a : Poly s) (d : ℕ) :
    eval (amplified a d) (triple d) = gamma (eval a d) := by
  rw [amplified,linear_eval,triple,product_eval,product_eval,reflect_eval,gamma,
    show d+d+d = d+(d+d) by omega,eval_shift]
  push_cast
  field_simp
  ring

theorem amplified_size {a : Poly s} (h : size a ≤ 2^(d+k)) :
    size (amplified a d) ≤ 2^(triple d + (3*k+3)) := by
  have hn := size_nonneg a
  have hp := product_size a (reflect a)
  rw [reflect_size] at hp
  have hc := (product_size (product a (reflect a)) a).trans
    (mul_le_mul_of_nonneg_right hp hn)
  refine (linear_size ..).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ (3:ℤ)*2^(d+d)),show |(-4:ℤ)| = 4 by decide]
  have h' : (2:ℤ)^d ≤ 2^(d+k) := pow_le_pow_right₀ (by decide) (by omega)
  rw [pow_add _ d d]
  calc
    _ ≤ (3:ℤ)*(2^(d+k) * 2^(d+k))*2^(d+k) + 4*(2^(d+k)*2^(d+k)*2^(d+k)) := by
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hc.trans ?_) (by norm_num)) <;> gcongr
    _ = 7 * 2^((d+k)+(d+k)+(d+k)) := by simp only [pow_add]; ring
    _ ≤ 2^3 * 2^((d+k)+(d+k)+(d+k)) := by gcongr; norm_num
    _ = _ := by rw [←pow_add]; unfold triple; congr 1; omega

namespace Fourier
variable {w a : ℕ} {u : Cuts}

def combined (gs : List (Gate (s+w+a))) (u : Cuts) (m : ℕ) :=
  product (u.poly s m) (coefficients gs).out

def output (gs : List (Gate (s+w+a))) (u : Cuts) (m : ℕ) :=
  amplified (combined gs u m) (m + exponent s gs.length)

def den (s d m : ℕ) := triple (m + exponent s d)

theorem combined_eval (gs : List (Gate (s+w+a))) (hs : 3 ≤ s) (he : 2 ∣ s) (hu : u.Valid m) :
    eval (combined gs u m) (m + exponent s gs.length) =
      u.val m * overlap (core gs) := by
  rw [combined,product_eval,hu.eval hs,overlap_eq hs he]

theorem output_eval (gs : List (Gate (s+w+a))) (hs : 3 ≤ s) (he : 2 ∣ s) (hu : u.Valid m) :
    eval (output gs u m) (den s gs.length m) = gamma (u.val m * overlap (core gs)) := by
  rw [output,den,amplified_eval,combined_eval gs hs he hu]

theorem combined_bound (gs : List (Gate (s+w+a))) (he : 2 ∣ s) (hu : u.Valid m) :
    size (combined gs u m) ≤ 2^(m + exponent s gs.length + (s/2+2)) := by
  have h : size (coefficients gs).out ≤ 4 * (2:ℤ)^(gs.length + 2*s) := by
    rw [coefficients_out]
    exact collect_l1 (stable gs)
  refine (product_size ..).trans ((mul_le_mul (hu.size s) h
    (size_nonneg _) (by positivity)).trans ?_)
  rw [show (4:ℤ)=2^2 by decide, ←pow_add,←pow_add]
  apply pow_le_pow_right₀ (by decide)
  unfold exponent
  obtain ⟨k,rfl⟩ := he
  omega

theorem output_abs (gs : List (Gate (s+w+a))) (he : 2 ∣ s) (hu : u.Valid m) :
    size (output gs u m) ≤ 2^(den s gs.length m + (3*(s/2)+9)) := by
  refine (amplified_size (combined_bound gs he hu)).trans_eq ?_
  rw [show 3*(s/2+2)+3 = 3*(s/2)+9 by omega]
  rfl

theorem output_mass (gs : List (Gate (s+w+a))) (he : 2 ∣ s) (hu : u.Valid m) :
    mass (output gs u m) (den s gs.length m) ≤ 2^(3*(s/2)+9) := by
  rw [size_mass,div_le_iff₀ (by positivity),mul_comm,←pow_add]
  exact_mod_cast output_abs gs he hu

end Fourier

end UnitaryQFT.Preprocessing.Calibration
