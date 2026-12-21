import UnitaryQFT.Product.RepresentPhase

/-! The retained fraction of pairs of shifts is close to one. Absorbing
this factor into the residual avoids charging a rejection probability as
an approximation error. It can only decrease each Fourier tail. -/
noncomputable section
namespace UnitaryQFT.Product.Represent
open Finset Matrix LinearQFT Cyclic.Modular
variable {M p : ℕ} [NeZero M] {I : Type} [Fintype I] [DecidableEq I]

def mass (p M : ℕ) (I : Type) [Fintype I] [DecidableEq I] [NeZero M] : ℝ :=
  (Fintype.card (Grid M I) : ℝ)^2 / 2^(p*Fintype.card (I ⊕ I))

theorem mass_pos (p M : ℕ) (I : Type) [Fintype I] [DecidableEq I] [NeZero M] :
    0 < mass p M I := by
  unfold mass
  positivity

theorem mass_pow (p M : ℕ) (I : Type) [Fintype I] [DecidableEq I] [NeZero M] :
    mass p M I = ((M:ℝ) / 2^p) ^ (Fintype.card I + Fintype.card I) := by
  simp only [mass,Grid,Fintype.card_fun,ZMod.card,Fintype.card_sum,Nat.cast_pow,
    div_pow,pow_mul,sq,pow_add,mul_div_mul_comm]

theorem mass_le (hp : M+1 = 2^p) (I : Type) [Fintype I] [DecidableEq I] :
    mass p M I ≤ 1 := by
  rw [mass_pow]
  exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by
    exact_mod_cast (show M ≤ 2^p by omega)) (by positivity))

theorem mass_near (hp : M+1 = 2^p) (hi : 256 * Fintype.card I ≤ 2^p) :
    ‖(mass p M I : ℂ) - 1‖ ≤ 1/128 := by
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (mass_le hp I)),mass_pow]
  have hm : (M : ℝ) + 1 = 2^p := by exact_mod_cast hp
  have he : (M:ℝ) / 2^p = 1 + -(1 / 2^p) := by field_simp; linarith
  have hh : -2 ≤ -(1 / (2:ℝ)^p) := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=p))
    linarith
  have hn : (Fintype.card I:ℝ) * (1 / 2^p) ≤ 1/256 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hi' : 256 * (Fintype.card I:ℝ) ≤ 2^p := by exact_mod_cast hi
    linarith
  have hb := one_add_mul_le_pow hh (Fintype.card I + Fintype.card I)
  rw [Nat.cast_add] at hb
  rw [he]
  linarith

theorem tail_contract (hp : M+1 = 2^p) (S : Finset (Grid M I)) (f : Grid M I → ℂ) :
    tail S (fun x => (mass p M I : ℂ) * f x) ≤ tail S f := by
  refine sum_le_sum fun u _ => ?_
  rw [show coeff (fun x => (mass p M I : ℂ)*f x) u = (mass p M I : ℂ)*coeff f u by
    simp only [coeff,mul_assoc,← Finset.mul_sum,mul_div_assoc]]
  rw [norm_mul,Complex.norm_of_nonneg (mass_pos p M I).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (mass_le hp I)

def mean {G : Type} [Fintype G] (f : G → G → ℂ) : ℂ :=
  (∑ x, ∑ y, f x y) / (Fintype.card G:ℂ)^2

theorem mean_bound {G : Type} [Fintype G] [Nonempty G] {f : G → G → ℂ}
    {d : ℝ} (h : ∀ t u, ‖f t u‖ ≤ d) : ‖mean f‖ ≤ d := by
  rw [mean,norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  have he := Batch.norm_sum_bound univ (fun t => ∑ u, f t u)
    (fun t _ => Batch.norm_sum_bound univ (f t) (fun u _ => h t u))
  rw [card_univ] at he
  exact he.trans_eq (by ring)

theorem mean_sub {G : Type} [Fintype G] {f g : G → G → ℂ}
    {d : ℝ} [Nonempty G] (h : ∀ t u, ‖f t u - g t u‖ ≤ d) : ‖mean f - mean g‖ ≤ d := by
  simpa only [mean,sum_sub_distrib,sub_div] using
    (mean_bound (f:=fun t u => f t u - g t u) h)

theorem residual_bound {H : W (2*p) I → W (2*p) I → ℂ}
    (hH : ∀ x y, ‖H x y‖ ≤ 1) (x y : Grid M I) : ‖residual p H x y‖ ≤ 1 := by
  unfold residual
  apply mean_bound
  intro t u
  rw [norm_mul,norm_turn,one_mul]
  exact hH _ _

theorem residual_near (hp : M+1 = 2^p) (hi : 256 * Fintype.card I ≤ 2^p)
    {H : W (2*p) I → W (2*p) I → ℂ}
    (hH : ∀ x y, ‖H x y - 1‖ ≤ 1/8) (x y : Grid M I) :
    ‖residual p H x y - 1‖ ≤ 5/32 := by
  let f (t u : Grid M I) := turn (angle p x y t u) * H (sampleX p t x) (sampleY p u y)
  have he : mean (fun _ _ : Grid M I => (1:ℂ)) = 1 := by
    have hc : (Fintype.card (Grid M I):ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp only [mean,sq,sum_const,nsmul_eq_mul,card_univ,mul_one]
    exact div_self (mul_ne_zero hc hc)
  change ‖mean f - 1‖ ≤ _
  rw [← he]
  apply mean_sub
  intro t u
  refine (norm_sub_le_norm_sub_add_norm_sub _ (turn (angle p x y t u)) _).trans ?_
  rw [show f t u - turn (angle p x y t u) = turn (angle p x y t u) *
    (H (sampleX p t x) (sampleY p u y) - 1) by simp [f,mul_sub]]
  rw [norm_mul,norm_turn,one_mul]
  exact (add_le_add (hH _ _) (turn_near hp hi x y t u)).trans (by norm_num)

end UnitaryQFT.Product.Represent
