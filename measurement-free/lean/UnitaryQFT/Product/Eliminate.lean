import UnitaryQFT.Product.Spectrum

/-! Eliminating the surviving modes of a cyclic product phase.
P and Q give the two changes to the arguments from a uniform seed w.
We average the circuit values themselves. Only the proof truncates. -/
noncomputable section
namespace UnitaryQFT.Product
open Finset Matrix

variable {M : ℕ} [NeZero M] {I J : Type} [Fintype I] [Fintype J]
variable (P Q : Matrix I J (ZMod M))

theorem preserve (x y : Grid M I) (h : Pᵀ * Q = 0)
    (hy : Pᵀ *ᵥ y = 0) (hx : Qᵀ *ᵥ x = 0) (w : Grid M J) :
    wave (x + P *ᵥ w) (y + Q *ᵥ w) = wave x y := by
  unfold wave
  rw [add_dotProduct,dotProduct_add,dotProduct_mulVec,← mulVec_transpose Q,hx,
     dotProduct_comm (P *ᵥ w),dotProduct_mulVec,← mulVec_transpose P,
     Matrix.mulVec_add,hy,mulVec_mulVec,h]
  simp

abbrev passes (u v : Grid M I) := Pᵀ *ᵥ u + Qᵀ *ᵥ v = 0

theorem mode (u v x y : Grid M I) (w : Grid M J) :
    wave u (x+P *ᵥ w) * wave v (y+Q *ᵥ w) =
    wave u x * wave v y * wave (Pᵀ *ᵥ u + Qᵀ *ᵥ v) w := by
  rw [wave_add,wave_add]
  simp only [wave,add_dotProduct,AddChar.map_add_eq_mul,dotProduct_mulVec,
    mulVec_transpose]
  ring

variable [DecidableEq J]

theorem mode_sum (u v x y : Grid M I) :
    (∑ w, wave u (x+P *ᵥ w) * wave v (y+Q *ᵥ w)) =
    if passes P Q u v then wave u x * wave v y * Fintype.card (Grid M J) else 0 := by
  classical
  simp_rw [mode]
  rw [← mul_sum,wave_sum]
  simp [passes,mul_ite]

variable [DecidableEq I] (S T : Finset (Grid M I))

/-- Each label pair that passes the checks gives zero phase on the retained inputs. -/
def screens (x y : Grid M I) : Prop :=
  ∀ u ∈ S, ∀ v ∈ T, passes P Q u v → u ⬝ᵥ x + v ⬝ᵥ y = 0

variable (R : Grid M I → Grid M I → ℂ)

def mix (x y : Grid M I) := ∑ w, R (x + P *ᵥ w) (y + Q *ᵥ w)

theorem constant_trunc {x y : Grid M I} (h : screens P Q S T x y) :
    mix P Q (trunc S T R) x y = mix P Q (trunc S T R) 0 0 := by
  unfold mix
  simp_rw [trunc_series]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  rw [← mul_sum,← mul_sum,mode_sum,mode_sum]
  split_ifs with hp
  · rw [wave,wave,← AddChar.map_add_eq_mul,h u hu v hv hp]
    simp [wave]
  · rfl

omit [Fintype I] [DecidableEq I] in
theorem mix_stability {F : Grid M I → Grid M I → ℂ} {δ : ℝ}
    (h : ∀ x y, ‖R x y - F x y‖ ≤ δ) (x y : Grid M I) :
    ‖mix P Q R x y - mix P Q F x y‖ ≤ Fintype.card (Grid M J) * δ := by
  rw [mix,mix,← sum_sub_distrib]
  simpa only [card_univ] using Batch.norm_sum_bound univ
    (fun w => R (x + P *ᵥ w) (y + Q *ᵥ w) - F (x + P *ᵥ w) (y + Q *ᵥ w))
    (δ := δ) (fun _ _ => h _ _)

theorem eliminate {x y : Grid M I} (h : screens P Q S T x y)
    {ε η : ℝ} (hS : ∀ y, tail S (fun a => R a y) ≤ ε) (hT : ∀ x, tail T (R x) ≤ η) :
    ‖mix P Q R x y - mix P Q R 0 0‖ ≤ Fintype.card (Grid M J) * (2*(ε + S.card*η)) := by
  have hb := mix_stability P Q R (trunc_error S T R hS hT)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (mix P Q (trunc S T R) x y) _).trans ?_
  rw [constant_trunc P Q S T R h,norm_sub_rev (mix P Q (trunc S T R) 0 0)]
  have hh := hb x y
  rw [constant_trunc P Q S T R h] at hh
  exact (add_le_add hh (hb 0 0)).trans (le_of_eq (by ring))

end UnitaryQFT.Product
