import UnitaryQFT.Inner.Estimates

/-! On the real part of the calibration interval, one threshold and one three-call amplification suffice. We may try all thresholds when testing small candidates. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Inner

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {n s b g k d : ℕ}
    {u : Circuit A} {U : Sq A}


open LinearQFT.Compiler

def normalize (e : Pos A ≃ Fin n) (u : Circuit A) (s k : ℕ) :=
  amplifyList e (seq u (attenuate A s k))

omit [Fintype A] [DecidableEq A] in
theorem normalize_size (e : Pos A ≃ Fin n) (hu : Size u g) (s k : ℕ) :
    Size (normalize e u s k) (891*(g+(450*s+65))+129) :=
  (hu.seq (attenuate_size _ s k)).amplifyList e

theorem poly_has {f : A → ℂ} (e : Pos A ≃ Fin n) (hu : Has u (diagonal f)) :
    Has (amplifyList e u) (diagonal fun x => poly (f x)) := by
  have hh := hu.amplifyList e
  rw [cubic,diagonal_conjTranspose,diagonal_mul_diagonal,diagonal_mul_diagonal] at hh
  convert hh using 1
  ext i j
  by_cases he : i = j <;> simp [he,poly,Pi.star_apply]

def Approx (u : Circuit A) (v : A → ℂ) (a : ℝ) : Prop :=
  ∃ f, Has u (diagonal f) ∧ ∀ x, ‖f x - v x‖ ≤ a

omit [Fintype A] in
theorem Approx.weaken {a b : ℝ} {v : A → ℂ} (hu : Approx u v a) (h : a ≤ b) :
    Approx u v b := by
  obtain ⟨f,hf,he⟩ := hu
  exact ⟨f,hf,fun x => (he x).trans h⟩

theorem normalize_has {v : A → ℂ} {a : ℝ} {z : ℂ} (hv : ∀ x, ‖v x‖ = 1)
    (hu : Approx u (fun x => z*v x) a)
    (e : Pos A ≃ Fin n) (hk : k < 2^s) (hl : |Sign.estimate s k| ≤ 1) (hz : ‖z‖ ≤ 1)
    (he : ‖(Sign.estimate s k:ℂ)*z-1/2‖ ≤ 2/(2:ℝ)^s) :
    Approx (normalize e u s k) v (15*(a+2/(2:ℝ)^s)) := by
  obtain ⟨f,hf,ha⟩ := hu
  have hc := hf.seq (attenuate_has A hk)
  rw [diagonal_mul_diagonal] at hc
  refine ⟨_,poly_has e hc,fun x => poly_close ?_ (hv x) ?_⟩
  · simpa only [diagonal_apply_eq] using entry_small hc e x x
  · have hh : ‖(Sign.estimate s k:ℂ)‖ ≤ 1 := by rwa [Complex.norm_real,Real.norm_eq_abs]
    have hm : ‖z*v x‖ ≤ 1 := by rw [norm_mul,hv,mul_one]; exact hz
    have hh' := close_prod hh hm (show ‖(Sign.estimate s k:ℂ)-Sign.estimate s k‖ ≤ 0 by simp) (ha x)
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((Sign.estimate s k:ℂ)*(z*v x)) _).trans
      (add_le_add (by simpa only [zero_add] using hh') ?_)
    rw [←mul_assoc,show v x/2 = 1/2*v x by ring,←sub_mul,norm_mul,hv,mul_one]
    exact he

theorem normalized_real {v : A → ℂ} {a z : ℝ} (hv : ∀ x, ‖v x‖ = 1)
    (hu : Approx u (fun x => (z:ℂ)*v x) a)
    (e : Pos A ≃ Fin n) (hl : 1/2 < z) (hz : z ≤ 1) (s : ℕ) :
    ∃ k < 2^s, Approx (normalize e u s k) v (15*(a+2/(2:ℝ)^s)) := by
  have h : 0 < z := by linarith
  obtain ⟨k,hk,hv',he⟩ := scalar_exists (show 0 ≤ 1/(2*z) by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith)) s
  refine ⟨_,hk,normalize_has hv hu e hk hv' (by simpa [abs_of_pos h] using hz) ?_⟩
  have hf : 1/(2*z)*z = 1/2 := by field_simp
  rw [←Complex.ofReal_mul,←Complex.ofReal_ofNat (n:=2),←Complex.ofReal_one,
    ←Complex.ofReal_div,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,←hf,←sub_mul,abs_mul,
    abs_of_pos h]
  simpa only [mul_one] using mul_le_mul he hz h.le (by positivity)

end Inner

end UnitaryQFT.Preprocessing.Wired
