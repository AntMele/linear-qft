import UnitaryQFT.Calibration.Gamma

/-! The exact scalar multiplying each transform is determined by the
same integer cutoffs as the amplification polynomial. Errors in the
two product layers are accounted for separately. -/
namespace UnitaryQFT.Preprocessing.Calibration.Fourier
open LinearQFT LinearQFT.Circuit Exact Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {s n w a d g C p : ℕ}

open Twirl Shifts

variable {m r : ℕ} {u : Cuts} {δ : ℝ}

theorem calibrated (gs : List (Gate (s+w+a))) (hs : 3 ≤ s) (he : 2 ∣ s)
    (hu : u.Valid m) (hd : ApproxBlock (productLayer s r) d δ) :
    let γ := eval (output gs u m) (den s gs.length m)
    ApproxBlock (γ^r • copies r (qft s))
      (amplifiedCost s r (gs.length+a+w) d m) (6*δ) := by
  have hc := hu.rescale (compiled gs)
  obtain ⟨b,hb,U,hU,hb',hA⟩ := packed_batch hc hd
  have ha := copies_hide (amplify_batch hU hA)
  have hcub : zeroBlock (init (Word s) (0 : Word b))
      (amplify (init (Word s) (0 : Word b)) U) =
      eval (output gs u m) (den s gs.length m) • qft s := by
    refine (amplify_cubic (init_iso _) hU).trans ?_
    change cubic (zeroBlock (init (Word s) 0) U) = _
    rw [hb',scalar_image (qft_iso _),output_eval gs hs he hu,overlap_smul]
  rw [zeros_word, width_word, hcub, copies_smul] at ha
  exact ha.mono (by unfold amplifiedCost; nlinarith [Nat.mul_le_mul_left r hb]) (by linarith)

theorem contract (gs : List (Gate (s+w+a))) (hs : 3 ≤ s) (he : 2 ∣ s) (hu : u.Valid m) :
    ‖eval (output gs u m) (den s gs.length m)‖ ≤ 1 := by
  have hx := overlap_contract (hu.rescale (compiled gs))
  rw [output_eval gs hs he hu,←overlap_smul]
  generalize overlap (u.val m • core gs) = z at *
  have h₀ : ‖z‖ ≤ 1 := hx
  rw [gamma,Complex.mul_conj',show 3*z - 4*(_*z) = ((3-4*‖z‖^2:ℝ):ℂ)*z by push_cast; ring]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,show |3-4*‖z‖^2| * ‖z‖ = |(3-4*‖z‖^2)*‖z‖| by
    rw [abs_mul,abs_of_nonneg (norm_nonneg z)],abs_le]
  have hpos := norm_nonneg z
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h₀) (sq_nonneg (2*‖z‖+1))]
  · nlinarith [mul_nonneg (add_nonneg hpos zero_le_one) (sq_nonneg (2*‖z‖-1))]

theorem precision (gs : List (Gate (s+w+a))) (hs : 3 ≤ s) (he : 2 ∣ s) (hu : u.Valid m)
    {η : ℝ} (h : ‖u.val m * overlap (core gs) - (2:ℂ)⁻¹‖ ≤ η) :
    ‖1-eval (output gs u m) (den s gs.length m)‖ ≤ 10*η := by
  have hx := overlap_contract (hu.rescale (compiled gs))
  rw [overlap_smul] at hx
  rw [output_eval gs hs he hu,norm_sub_rev]
  exact (scalar_error hx).trans (mul_le_mul_of_nonneg_left h (by norm_num))

end UnitaryQFT.Preprocessing.Calibration.Fourier
