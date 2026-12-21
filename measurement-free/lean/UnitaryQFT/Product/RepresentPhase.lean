import UnitaryQFT.Product.Represent

/-! The exact cyclic phase and the small residual left by a pair of
integer representatives. All products in the dot product below are
formed before reducing modulo either modulus. -/
noncomputable section
namespace UnitaryQFT.Product.Represent
open Finset Matrix LinearQFT Cyclic.Modular
variable {M p : ℕ} [NeZero M] {I : Type} [Fintype I] [DecidableEq I]

theorem delta_mod (t x : ZMod M) : (delta t x : ZMod M) = x := by
  simp [delta]

theorem delta_abs (t x : ZMod M) : |(delta t x : ℝ)| ≤ M := by
  have ha := ZMod.val_lt (t+x)
  have hb := ZMod.val_lt t
  exact_mod_cast (show |delta t x| ≤ (M:ℤ) by rw [abs_le,delta]; omega)

private theorem std_int (a : ℤ) :
    ZMod.stdAddChar (a : ZMod M) = turn ((a:ℝ) / M) := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_intCast,turn,phase]
  push_cast
  ring_nf

def angle (p : ℕ) (x y t u : Grid M I) : ℝ :=
  - (∑ i, (delta (t i) (x i) : ℝ) * (delta (u i) (y i) : ℝ)) / (M * 2^(2*p))

omit [DecidableEq I] in
theorem phase_eq (hp : M+1 = 2^p) (x y t u : Grid M I) :
    wave (sampleX p t x) (sampleY p u y) = wave x y * turn (angle p x y t u) := by
  let a := ∑ i, delta (t i) (x i) * delta (u i) (y i)
  have hm : (a : ZMod M) = x ⬝ᵥ y := by
    simp [a,dotProduct,delta_mod]
  have ht : ((((2:ℤ)^p+1)*a : ℤ) : Word (2*p)) = sampleX p t x ⬝ᵥ sampleY p u y := by
    simp only [a,dotProduct,sampleX,sampleY,Int.cast_mul,Int.cast_add,Int.cast_pow,
      Int.cast_ofNat,Int.cast_one,Int.cast_sum,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have he : angle p x y t u = -(a:ℝ)/(M*2^(2*p)) := by simp [a,angle]
  rw [wave,wave,← hm,← ht,std_int,std_int,← turn_add,he]
  congr 1
  push_cast
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have h : (M:ℝ)+1 = 2^p := by exact_mod_cast hp
  field_simp
  rw [two_mul,pow_add,← h]
  ring

omit [DecidableEq I] in
theorem angle_le (hp : M+1 = 2^p) (x y t u : Grid M I) :
    |angle p x y t u| ≤ Fintype.card I / (2:ℝ)^p := by
  have hM : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hm : (M:ℝ) ≤ 2^p := by exact_mod_cast (show M ≤ 2^p by omega)
  rw [angle,abs_div,abs_neg,abs_of_pos (by positivity : 0 < M*(2:ℝ)^(2*p))]
  rw [div_le_iff₀ (by positivity),two_mul,pow_add]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : I, (M:ℝ)*2^p := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (delta_abs _ _) ((delta_abs _ _).trans hm) (abs_nonneg _) hM.le
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      field_simp

omit [DecidableEq I] in
theorem turn_near (hp : M+1 = 2^p) (hi : 256 * Fintype.card I ≤ 2^p)
    (x y t u : Grid M I) :
    ‖turn (angle p x y t u) - 1‖ ≤ 1/32 := by
  apply (turn_small _).trans
  have ha : |angle p x y t u| ≤ 1/256 := by
    apply (angle_le hp x y t u).trans
    rw [div_le_iff₀ (by positivity)]
    have hi' : 256 * (Fintype.card I:ℝ) ≤ 2^p := by exact_mod_cast hi
    linarith
  nlinarith [Real.pi_le_four,abs_nonneg (angle p x y t u)]

end UnitaryQFT.Product.Represent
