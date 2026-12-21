import UnitaryQFT.Calibration.Program

/-! Inputs to the inverse-powers construction of Appendix M. The
absolute coefficient sum satisfies the stronger bound P. This also
bounds every individual coefficient and all signed partial sums. -/
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT Exact Finset
open scoped ComplexConjugate

variable {s n d m k : ℕ}
open Twirl

structure Ready (p v : ℕ) (a : Poly s) (d : ℕ) : Prop where
  degree : (2^s)^10 ≤ 2^p
  precision : d ≤ v*(p+1)
  weight : mass a d ≤ 2^p
  close : ‖1-eval a d‖ ≤ 1/(2:ℝ)^(128*p)

namespace Ready

variable {p v : ℕ} {a : Poly s}

theorem size_le (h : Ready p v a d) : size a ≤ 2^(d+p) := by
  have ha := h.weight
  rw [size_mass,div_le_iff₀ (by positivity),mul_comm,←pow_add] at ha
  exact_mod_cast ha

theorem bits (h : Ready p v a d) (i : Word s) :
    |a i| ≤ 2^((v+1)*(p+1)) := by
  refine (entry_bound ..).trans (h.size_le.trans (pow_le_pow_right₀ (by decide) ?_))
  rw [add_mul]
  have := h.precision
  omega

theorem conjugate (h : Ready p v a d) : Ready p v (reflect a) d := by
  refine ⟨h.degree,h.precision,?_,?_⟩
  · rw [size_mass,reflect_size,←size_mass]; exact h.weight
  · rw [reflect_eval,show (1:ℂ)-conj (eval a d) = conj (1-eval a d) by simp,RCLike.norm_conj]
    exact h.close

end Ready

variable {p v : ℕ}

theorem min_width (hs : 3 ≤ s) (h : (2^s)^10 ≤ 2^p) :
    2 ≤ p ∧ 3*(s/2)+9 ≤ p ∧ s ≤ p+1 := by
  rw [←pow_mul] at h
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  omega

theorem Local.Valid.ready {g : ℕ} {L : Local s}
    (h : L.Valid (2*Dyadic.wordWidth p) g (v*(p+1))) (hq : (2^s)^10 ≤ 2^p) :
    Ready p v L.coeff L.scale := by
  have hh := min_width h.bits hq
  refine ⟨hq,h.scale_le,h.mass_le.trans ?_,h.loss_le.trans ?_⟩
  · exact (show (4:ℝ) ≤ 2^2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hh.1)
  · apply one_div_le_one_div_of_le (by positivity)
    have hm := (Fourier.resolution_bound p).1
    unfold Fourier.resolution at hm
    exact pow_le_pow_right₀ (by norm_num) (by omega)

namespace Fourier
open Shifts
variable {w a : ℕ}

theorem high_accuracy (p : ℕ) :
    70/(2:ℝ)^resolution p ≤ 1/2^(128*p) := by
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (resolution_bound p).1
  rw [pow_add] at hh
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show 0 ≤ (2:ℝ)^(128*p) by positivity]

theorem complete {C : ℕ} (gs : List (Gate (s+w+a)))
    (hs : 3 ≤ s) (he : 2 ∣ s) (hq : (2^s)^10 ≤ 2^p) (hg : gs.length ≤ C*s)
    (hl : 9/10 ≤ ‖overlap (core gs)‖) :
    let m := resolution p
    let r := (runPlan gs m).out
    r.cuts.Valid m ∧ Ready p (3*(C+4100)) r.poly r.exp ∧
    ‖eval r.poly r.exp‖ ≤ 1 ∧
    ∀ {l g : ℕ} {δ : ℝ}, ApproxBlock (productLayer s l) g δ →
      ApproxBlock ((eval r.poly r.exp)^l • copies l (qft s))
        (amplifiedCost s l (gs.length+a+w) g m) (6*δ) := by
  have hm : 4 ≤ resolution p := by have := (resolution_bound p).1; omega
  obtain ⟨hu,hz⟩ := choose_correct gs hs he hm hl
  have hp := min_width hs hq
  simp only [plan_eq gs hs he hm hl]
  refine ⟨hu,⟨hq,?_,(output_mass gs he hu).trans (pow_le_pow_right₀ (by norm_num) hp.2.1),
    hz.trans (high_accuracy p)⟩,contract gs hs he hu,fun h => calibrated gs hs he hu h⟩
  have hh := hg.trans (Nat.mul_le_mul_left _ hp.2.2)
  have := (resolution_bound p).2
  rw [mul_assoc,add_mul]
  unfold den triple exponent
  omega

end Fourier
end UnitaryQFT.Preprocessing.Calibration
