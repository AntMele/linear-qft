import UnitaryQFT.Product.Eliminate

/-! A finite criterion for the cyclic construction of Appendix G.
Only the two unaveraged subcircuits and a reversible address computation
enter the cost. The sparse checks and the tail estimates enter the error. -/
noncomputable section
namespace UnitaryQFT.Product
open Finset Matrix LinearQFT LinearQFT.Circuit Encoding Shifts

variable {b c r g n : ℕ}

theorem entry_le {A : Type} [Reg A] [Fintype A] [DecidableEq A]
    {U : Sq A} (h : Compiles U g) (x : A) : ‖U x x‖ ≤ 1 := by
  obtain ⟨w,_,W,hW,rfl⟩ := h
  rw [read_block]
  exact entry_norm_bound_of_unitary (U := W) (mem_unitaryGroup_iff'.mpr hW.iso.gram) _ _

theorem scalar_lower {Ω : Type} [Fintype Ω] (F : Ω → ℂ)
    (h : ∀ w, ‖F w - 1‖ ≤ 1/4) (hc : 3*2^r ≤ 4*Fintype.card Ω) :
    1/2 ≤ ‖(∑ w, F w) / (2:ℂ)^r‖ := by
  rw [norm_div,norm_pow,Complex.norm_ofNat,le_div_iff₀ (by positivity)]
  have he : ‖(∑ w, F w) - Fintype.card Ω‖ ≤ Fintype.card Ω * (1/4 : ℝ) := by
    simpa [sum_sub_distrib] using Batch.norm_sum_bound univ (fun w => F w - 1)
      (δ := 1/4) (fun w _ => h w)
  have hlo := norm_sub_norm_le ((Fintype.card Ω : ℂ)) (∑ w, F w)
  rw [norm_sub_rev,Complex.norm_natCast] at hlo
  have hc' : (3:ℝ)*2^r ≤ 4*Fintype.card Ω := by exact_mod_cast hc
  linarith

theorem valid_upper {Ω : Type} [Fintype Ω] {p : Word r → Option Ω}
    (hp : ∀ F : Ω → ℂ, (∑ i, (p i).elim 0 F) = ∑ w, F w) :
    (Fintype.card Ω : ℝ) ≤ 2^r := by
  have hv := hp (fun _ => 1)
  have h : ‖∑ i, (p i).elim (0:ℂ) (fun _ => 1)‖ ≤ Fintype.card (Word r) * (1:ℝ) :=
    Batch.norm_sum_bound _ _ (fun i _ => by cases p i <;> simp)
  rw [hv] at h
  simpa [Word] using h

/-- Product of one corrected phase and one sampled core value. -/
theorem one_term {C U D W R : ℂ} {a e : ℝ}
    (hc : ‖C‖ ≤ 1) (hr : ‖R‖ ≤ 1) (ha : ‖C*W-D‖ ≤ a) (he : ‖U-W*R‖ ≤ e) :
    ‖C*U-D*R‖ ≤ a+e := by
  rw [show C*U-D*R = (C*W-D)*R + C*(U-W*R) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hr).trans ha
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans he

variable {M : ℕ} [NeZero M] {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

def substituted (P Q : Matrix I J (ZMod M)) (x y : Shift n → Grid M I)
    (f : Grid M I → Grid M I → Word b) (t : Shift n) (w : Grid M J) :=
  f (x t + P *ᵥ w) (y t + Q *ᵥ w)

/-- The comparison to the constant uses all seeds, including their
normalization. In particular there is no exponentially accurate division
by the probability that a random bit string is valid. -/
theorem average_error {P Q : Matrix I J (ZMod M)} {x y : Shift n → Grid M I}
    {f : Grid M I → Grid M I → Word b} {R : Grid M I → Grid M I → ℂ}
    {U : Sq (Word b)} {C : Sq (Shift n)} {S T : Finset (Grid M I)}
    {a e ε η : ℝ} (t : Shift n) (hc : ‖C t t‖ ≤ 1)
    (ho : Pᵀ * Q = 0) (hy : Pᵀ *ᵥ y t = 0) (hx : Qᵀ *ᵥ x t = 0)
    (hs : screens P Q S T (x t) (y t))
    (hR : ∀ x y, ‖R x y‖ ≤ 1)
    (hS : ∀ y, tail S (fun a => R a y) ≤ ε) (hT : ∀ x, tail T (R x) ≤ η)
    (hu : ∀ x y, ‖U (f x y) (f x y) - wave x y * R x y‖ ≤ e)
    (hd : ‖C t t * wave (x t) (y t) - χ (t.1*t.2)‖ ≤ a)
    (hv : (Fintype.card (Grid M J) : ℝ) ≤ 2^r)
    {δ : ℝ} (hδ : 0 ≤ δ) (he : a + e + 2*(ε+S.card*η) ≤ δ) :
    ‖C t t * ((∑ w, U (substituted P Q x y f t w) (substituted P Q x y f t w)) / 2^r) -
      (mix P Q R 0 0 / 2^r) * χ (t.1*t.2)‖ ≤ δ := by
  let V w := U (substituted P Q x y f t w) (substituted P Q x y f t w)
  let D := χ (t.1*t.2)
  have h : ‖C t t * (∑ w, V w) - D * mix P Q R (x t) (y t)‖ ≤
      Fintype.card (Grid M J) * (a + e) := by
    rw [mix,mul_sum,mul_sum,← sum_sub_distrib,← card_univ]
    refine Batch.norm_sum_bound _ _ fun w _ => one_term hc (hR _ _) hd ?_
    have hw := hu (x t + P *ᵥ w) (y t + Q *ᵥ w)
    rw [preserve P Q _ _ ho hy hx] at hw
    exact hw
  have h' : ‖D * mix P Q R (x t) (y t) - D * mix P Q R 0 0‖ ≤
      Fintype.card (Grid M J) * (2*(ε + S.card*η)) := by
    rw [← mul_sub,norm_mul,show ‖D‖ = 1 from norm_χ _,one_mul]
    exact eliminate _ _ _ _ _ hs hS hT
  rw [mul_comm _ (χ _),← mul_div_assoc,← mul_div_assoc,← sub_div,norm_div,norm_pow,
    Complex.norm_ofNat,div_le_iff₀ (by positivity),mul_comm δ]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (D * mix P Q R (x t) (y t)) _).trans
    ((add_le_add h h').trans ?_)
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (mul_le_mul_of_nonneg_right hv hδ)

end UnitaryQFT.Product
