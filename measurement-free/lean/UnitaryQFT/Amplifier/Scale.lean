import UnitaryQFT.Amplifier.Layer

/-! Distribute the m-bit threshold uniformly and undo the Hadamards. The entry at zero approximates the reciprocal of twice the target scale. -/
namespace UnitaryQFT.Preprocessing.Amplifier
open LinearQFT LinearQFT.Circuit Matrix Listing Listing.Control

open LinearQFT.Compiler
open scoped Matrix.Norms.L2Operator

def scaleList (m : ℕ) :=
  let hs := more (m+1) (spread m)
  hs ++ calibratedSign m ++ Binary.backwards hs

noncomputable def scaleUnit (m : ℕ) :=
  let H := plusGate m
  Hᴴ * (diagonal (Sign.flip (w:=m) (Sign.round m factor)) * H)

theorem scale_spec (m : ℕ) :
    Acts (scaleList m) (line (m+1)) (line (m+1)) (scaleUnit m) 0 := by
  have hh : Acts (more (m+1) (spread m)) (line (m+1)) (line (m+1)) (plusGate m) 0 :=
    more_spec _ _
  have hs := hh.applyExact (exact_iff.mp (calibrated_spec m))
  exact hs.applyExact (exact_iff.mp (hh.inverse (plus_iso m)))

theorem scale_entry (m : ℕ) :
    scaleUnit m 0 0 = (Sign.estimate m (Sign.round m factor) : ℂ) := by
  have hh := plus_zero m
  rw [mul_basis] at hh
  have he (j : Word m) : plusGate m j 0 = sc m := congrFun hh j
  have hstar : star (sc m) = sc m := by simp [sc]
  unfold scaleUnit
  rw [Matrix.mul_apply]
  simp only [diagonal_mul,conjTranspose_apply,he,hstar,←Finset.mul_sum,
    ←Finset.sum_mul,Sign.flip_sum (lt_unit m).le]
  rw [mul_comm _ (sc m),←mul_assoc,sc_mul]
  field_simp

theorem scale_close (m : ℕ) :
    ‖scaleUnit m 0 0 - (factor:ℂ)‖ ≤ 2/(2:ℝ)^m := by
  rw [scale_entry,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (Sign.rounded factor_small m).2

theorem scale_size (m : ℕ) :
    (scaleList m).length ≤ 448*m+64 := by
  have h₀ : (more (m+1) (spread m)).length = m := by simp [more,spread_length]
  have h₁ := Binary.backwards_size (more (m+1) (spread m))
  have h₂ : (calibratedSign m).length ≤ 440*m+64 := compareSize _ _ _ _
  simp only [scaleList,List.length_append]
  omega

end UnitaryQFT.Preprocessing.Amplifier
