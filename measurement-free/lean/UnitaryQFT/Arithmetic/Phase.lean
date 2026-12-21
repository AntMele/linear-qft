import UnitaryQFT.Arithmetic.Karatsuba
import UnitaryQFT.Arithmetic.Precision

/-! A subquadratic two-register phase. Compute the product, apply
the gradient and uncompute. Calibrate the scalar once, at the end. -/
noncomputable section
namespace UnitaryQFT.Arithmetic
open Matrix LinearQFT LinearQFT.Circuit Finset Encoding Shifts
open scoped Matrix.Norms.L2Operator ComplexConjugate Real

variable {m n g : ℕ}

open Twirl
variable {s d : ℕ}

private theorem product_block {f : Word n → ℂ} {c : ℕ} {e : ℝ} {z : ℂ}
    (hs : s ≤ n) (hp : Computes (fun x : Shift s => x.1*x.2) c)
    (hf : Compiles (diagonal f) g) (he : ∀ i, ‖f i - χ i * z‖ ≤ e) (h : 0 ≤ e) :
    ApproxBlock (z • phasePair (full s)) (g+3*n+2*c) e := by
  have hc := Product.computed_pull (hp.map (Projection.scaledWord s n s)) hf
  rw [width_word] at hc
  refine ⟨_,hc,?_⟩
  have eq : z • phasePair (full s) = diagonal (fun x : Shift s => χ (x.1*x.2) * z) := by
    ext x y
    by_cases h : x = y <;> simp [h,phasePair,full_phase,mul_comm]
  rw [eq]
  apply (operator_error_iff _ _ h).mp
  apply diagonal_near h
  intro x
  simpa only [diagonal_apply_eq,χ_scaled hs,ZMod.natCast_zmod_val] using
    he (scaled n s (x.1*x.2).val)

private theorem phase_cost : ∃ C : ℕ, ∀ {s d : ℕ}, s ≤ 2^d →
    ∃ z : ℂ, 1/2 ≤ ‖z‖ ∧
    ApproxBlock (z • phasePair (full s)) (C*3^d) (1/(2:ℝ)^(2*s+6)) := by
  obtain ⟨K,hK⟩ := karatsuba
  refine ⟨340000000000*3^3 + 200 + 2*K,?_⟩
  intro s d hs
  let n := digits (2*(d+3)+2) (d+3)
  have he : 2*s+6 ≤ 2^(d+3) := by rw [pow_add]; have := Nat.two_pow_pos d; omega
  have hn : s ≤ n := by unfold n digits; omega
  obtain ⟨f,z,hf,hz,ha⟩ := short_gradient (d:=d+3) (n:=n) rfl rfl
  refine ⟨z,hz,(product_block hn (hK hs) hf ha (by positivity)).mono ?_
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he))⟩
  have h₀ : 2^d ≤ 3^d := Nat.pow_le_pow_left (by decide) _
  have h₁ := Nat.lt_two_pow_self (n:=d)
  unfold n digits
  rw [pow_add,pow_add,add_mul,add_mul,mul_assoc 2 K]
  omega

theorem product : ∃ C : ℕ, ∀ {s d : ℕ}, s ≤ 2^d →
    ∃ w ≤ C*3^d, ∃ U : Sq (Shift s × Word w),
      Alphabet U (C*3^d) (C*3^d) ∧
      let J := init (Shift s) (0 : Word w)
      ‖U * J - J * phasePair (full s)‖ ≤ 1 / (2:ℝ)^s := by
  obtain ⟨K,hK⟩ := phase_cost
  refine ⟨9*(303*K+72000),?_⟩
  intro s d hs
  obtain ⟨z,hz,_,⟨w,hw,V,hV,rfl⟩,hd⟩ := hK hs
  have hF : IsIso (phasePair (full s)) := diagonal_iso fun _ => norm_turn _
  obtain ⟨W,hW,herr⟩ := calibrate_gates hV hF hz hd (2*s+6)
  have h₀ : s ≤ 3^d := hs.trans (Nat.pow_le_pow_left (by decide) _)
  have h₁ : 0 < 3^d := by positivity
  have h₂ : 9*(303*K+72000)*3^d = 9*(303*(K*3^d)+72000*3^d) := by ring
  refine ⟨_,?_,W,(Alphabet.of_gates hW).mono ?_ ?_,Product.accuracy s herr⟩ <;> rw [h₂] <;> omega

end UnitaryQFT.Arithmetic
