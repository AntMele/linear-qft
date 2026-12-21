import UnitaryQFT.Calibration.Round
import UnitaryQFT.Calibration.Twirl

/-! Calibration from the simulated overlap. The only approximation
is in choosing the cutoffs. The polynomial retains the actual value
of the scalar after these cutoffs have been used. -/
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT Exact Finset
open scoped ComplexConjugate

variable {s n d m k : ℕ}
namespace Cuts

theorem enough (hm : 4 ≤ m) : 1/(2:ℝ)^m ≤ 1/16 :=
  one_div_le_one_div_of_le (by norm_num)
    ((by norm_num : (16:ℝ) ≤ 2^4).trans (pow_le_pow_right₀ (by norm_num) hm))

theorem diamond {w : ℂ} (h : ‖w‖ ≤ 5/8) : |w.re|+|w.im| ≤ 1 := by
  have he : |w.re|^2+|w.im|^2 = ‖w‖^2 := by
    rw [sq_abs,sq_abs,Complex.sq_norm,Complex.normSq_apply,sq,sq]
  apply le_of_sq_le_sq _ zero_le_one
  nlinarith [sq_nonneg (|w.re|-|w.im|),
    pow_le_pow_left₀ (norm_nonneg w) h 2]

theorem correct {z : Gaussian} {β : ℂ}
    (hm : 4 ≤ m) (hl : 9/10 ≤ ‖β‖) (hu : ‖β‖ ≤ 1)
    (hz : ‖z.val d - β‖ ≤ 1/(2:ℝ)^m) :
    let u := compute z d m
    u.Valid m ∧ ‖u.val m * β - (2:ℂ)⁻¹‖ ≤ 7/(2:ℝ)^m := by
  have hn : 4/5 ≤ ‖z.val d‖ := by
    have hh := norm_sub_norm_le β (z.val d)
    rw [norm_sub_rev] at hh
    linarith [enough hm]
  have h₀ : z.val d ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have he := inverse h₀
  have ha : ‖aim z d‖ ≤ 5/8 := by
    have hh := congrArg norm he
    rw [norm_mul,norm_inv,Complex.norm_ofNat] at hh
    nlinarith [mul_le_mul_of_nonneg_left hn (norm_nonneg (aim z d))]
  have hh := diamond ha
  have hf := fraction_eq m (z.re*2^d) (-z.im*2^d) (2*z.normSq) (norm_pos h₀)
  intro u
  constructor
  · rw [show u = _ from hf]
    exact round_valid hh m
  have hr : ‖u.val m - aim z d‖ ≤ 6/(2:ℝ)^m := by
    rw [show u = _ from hf]
    simpa only [val,roundedPhase,Nat.cast_pow,Nat.cast_ofNat] using
      roundedPhase_error hh (by positivity : 0 < (2:ℕ)^m)
  calc
    _ = ‖(u.val m - aim z d)*β + aim z d*(β - z.val d)‖ := by
      rw [←he]; congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ 6/(2:ℝ)^m + 1/(2:ℝ)^m := by
      rw [norm_mul,norm_mul,norm_sub_rev β]
      exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hu).trans hr)
        ((mul_le_of_le_one_left (norm_nonneg _) (by linarith : ‖aim z d‖ ≤ 1)).trans hz)
    _ = _ := by ring

end Cuts

namespace Fourier
open Twirl
variable {w a : ℕ}

def guard (s m : ℕ) := s + (s/2+2) + m

def choose (gs : List (Gate (s+w+a))) (m : ℕ) :=
  Cuts.compute (evaluate (coefficients gs).out (guard s m))
    (shift s (guard s m) (exponent s gs.length)) m

theorem approximation (gs : List (Gate (s+w+a))) (hs : 3 ≤ s) (he : 2 ∣ s) (m : ℕ) :
    ‖(evaluate (coefficients gs).out (guard s m)).val
      (shift s (guard s m) (exponent s gs.length)) - overlap (core gs)‖ ≤ 1/(2:ℝ)^m := by
  rw [←overlap_eq gs (hs:=hs) (h:=he)]
  refine (estimate _ (by omega) _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (mass_bound he gs) (by positivity)).trans_eq ?_
  rw [guard,pow_add,pow_add,pow_add (2:ℝ) (s/2)]
  field_simp
  ring

theorem choose_correct (gs : List (Gate (s+w+a))) (hs : 3 ≤ s) (he : 2 ∣ s) (hm : 4 ≤ m)
    (hl : 9/10 ≤ ‖overlap (core gs)‖) :
    (choose gs m).Valid m ∧
    ‖1-eval (output gs (choose gs m) m) (den s gs.length m)‖ ≤ 70/(2:ℝ)^m := by
  obtain ⟨hu,hz⟩ := Cuts.correct hm hl (overlap_contract (compiled gs))
    (approximation gs hs he m)
  exact ⟨hu,(precision gs hs he hu hz).trans_eq (by ring)⟩

end Fourier
end UnitaryQFT.Preprocessing.Calibration
