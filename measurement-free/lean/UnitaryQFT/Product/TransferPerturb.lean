import UnitaryQFT.Product.TransferPositive
import UnitaryQFT.Product.RepresentCombined
import UnitaryQFT.Product.ResidualFirst

/-! Appendix G.3. Changing the mask by an amplitude bounded by ε in
each coordinate perturbs the accepted vector by at most ε in ℓ². -/
noncomputable section
namespace UnitaryQFT.Product.Transfer
open LinearQFT Finset Seed Residual
open scoped Classical ComplexConjugate Real
variable {R : Type} [Fintype R] [DecidableEq R] {k m C : ℕ}

theorem weighted (g : Planes R m → Planes R m → ℂ) (h : Twist g)
    (hu : ∀ r s, ‖g r s‖ = 1) (b : Planes R m → ℂ)
    {ε : ℝ} (hb : ∀ r, ‖b r‖ ≤ ε) :
    ∑ s, ‖(∑ r, b r * g r s) / (Fintype.card (Planes R m) : ℂ)‖^2 ≤ ε^2 := by
  let n := Fintype.card (Planes R m)
  have hn : (0:ℝ) < n := by exact_mod_cast Fintype.card_pos
  simp only [norm_div,div_pow,Complex.norm_natCast]
  rw [← sum_div,div_le_iff₀ (pow_pos hn _)]
  have he : (∑ s, ‖∑ r, b r * g r s‖^2) = ∑ r, (n:ℝ)*‖b r‖^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm,sum_eq_single r]
    · simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,hu,mul_one]
      simp [n]
    · intro t _ hne
      simp only [map_mul,mul_mul_mul_comm (b r) _ (conj (b t)),← mul_sum,
        h.orthogonal r t (Ne.symm hne),mul_zero]
    · simp
  rw [he]
  refine le_trans (sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hb r) 2) hn.le) ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  change (n:ℝ)*(n*ε^2) ≤ ε^2*n^2
  exact le_of_eq (by ring)

def perturbed (F : Seed.Family k C R) (a : Fin m → (Fin k ⊕ R) → ℝ)
    (L : ℝ) (b : Planes R m → ℂ) (s : Planes R m) (x : Grid (2^m) (Fin k)) :=
  if Seed.weight (F.guess s) ≤ L then
    (∑ r, b r * F.twist a (Mask.maskEquiv (Mask.translate F)) x r s) /
      Fintype.card (Planes R m) else 0

theorem perturbed_norm (F : Seed.Family k C R) (a : Fin m → (Fin k ⊕ R) → ℝ)
    (L : ℝ) (b : Planes R m → ℂ) (hb : ∀ r, ‖b r‖ ≤ 1) (x : Grid (2^m) (Fin k)) :
    ∑ s, ‖perturbed F a L b s x‖^2 ≤ 1 := by
  have hh := weighted _ (F.triangular a _ (Mask.carry F) (Mask.carry_low F)
    (Mask.mask_linear F) x) (fun _ _ => amplitude_norm ..) b hb
  rw [one_pow] at hh
  refine le_trans (sum_le_sum ?_) hh
  intro s _
  unfold perturbed
  split
  · exact le_rfl
  · simp [sq_nonneg]

theorem error_vector (F : Seed.Family k C R) (a : Fin m → (Fin k ⊕ R) → ℝ)
    (L : ℝ) (b : Planes R m → ℂ) {ε : ℝ} (hb : ∀ r, ‖b r-1‖ ≤ ε)
    (x : Grid (2^m) (Fin k)) :
    ∑ s, ‖perturbed F a L b s x - F.accepted a (Mask.maskEquiv (Mask.translate F)) L x s‖^2 ≤
      ε^2 := by
  refine le_trans (sum_le_sum ?_) (weighted _ (F.triangular a _ (Mask.carry F) (Mask.carry_low F) (Mask.mask_linear F) x)
    (fun _ _ => amplitude_norm ..) (fun r => b r-1) hb)
  intro s _
  simp only [perturbed,Family.accepted,Family.twist]
  split
  · rw [← sub_div,← sum_sub_distrib]
    simp only [sub_mul,one_mul]
    exact le_rfl
  · simp [sq_nonneg]


theorem cross {J : Type} [Fintype J] (x y : J → ℂ) {ε : ℝ} (he : 0 ≤ ε)
    (hx : ∑ j, ‖x j‖^2 ≤ ε^2) (hy : ∑ j, ‖y j‖^2 ≤ 1) :
    ‖∑ j, x j * conj (y j)‖ ≤ ε := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,RCLike.norm_conj]
  apply le_of_sq_le_sq _ he
  exact (sum_mul_sq_le_sq_mul_sq univ (fun j => ‖x j‖) (fun j => ‖y j‖)).trans
    ((mul_le_mul hx hy (by positivity) (sq_nonneg _)).trans_eq (mul_one _))

theorem cross_sub {J : Type} [Fintype J] (x y u v : J → ℂ)
    {ε : ℝ} (he : 0 ≤ ε) (hx : ∑ j, ‖x j-u j‖^2 ≤ ε^2)
    (hy : ∑ j, ‖y j-v j‖^2 ≤ ε^2)
    (hu : ∑ j, ‖u j‖^2 ≤ 1) (hv : ∑ j, ‖y j‖^2 ≤ 1) :
    ‖(∑ j, x j * conj (y j)) - ∑ j, u j * conj (v j)‖ ≤ 2*ε := by
  have ha := cross (fun j => x j-u j) y he hx hv
  have hb := cross (fun j => y j-v j) u he hy hu
  rw [← Complex.norm_conj,map_sum] at hb
  simp only [map_mul,starRingEnd_self_apply,mul_comm _ (u _)] at hb
  rw [two_mul]
  refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans (add_le_add ha hb))
  congr 1
  simp only [← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [map_sub]; ring


theorem average_difference {I : Type} [Fintype I] [Nonempty I] {f g : I → ℂ}
    {d : ℝ} (h : ∀ i, ‖f i - g i‖ ≤ d) :
    ‖(∑ i, f i)/Fintype.card I - (∑ i, g i)/Fintype.card I‖ ≤ d := by
  rw [← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  exact (norm_sum_le _ _).trans (by simpa [mul_comm] using sum_le_sum (s:=univ) (fun i _ => h i))

theorem shared_near (F : Seed.Family k C R) (a : Fin m → (Fin k ⊕ R) → ℝ)
    (L : ℝ) (b : Planes R m → ℂ) {ε : ℝ} (he : 0 ≤ ε) (hb : ∀ r, ‖b r-1‖ ≤ ε)
    {w : ℕ} (hw : 28 ≤ w) (h : ∀ j i, |a j i| ≤ π / 2^w)
    (hl : (m:ℝ) * ((C:ℝ)+1) * k * (π^2 / 4^w) ≤ L/2)
    (hn : ∀ x, ∑ s, ‖perturbed F a L b s x‖^2 ≤ 1) (x : Grid (2^m) (Fin k)) :
    ‖shared (perturbed F a L b) x - 1‖ ≤ 2*ε + 2*eta k m L := by
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (Residual.inner (Mask.translate F) F a L x) _).trans (add_le_add ?_
      (inner_uniform _ _ _ hw h hl (Mask.accepted_norm F a _) x))
  simp only [Residual.inner,shared,ac,← sum_div]
  rw [sum_comm]
  conv_lhs => arg 1; rhs; lhs; rw [sum_comm]
  refine average_difference fun t => ?_
  exact cross_sub _ _ _ _ he (error_vector F a L b hb _) (error_vector F a L b hb _)
    (Mask.accepted_norm F a L _) (hn _)


local notation "G" => Grid (2^m) (Fin k)

theorem mixed_close (F : Seed.Family k C R)
    (a : G → G → Fin m → (Fin k ⊕ R) → ℝ)
    (L : ℝ) (b : G → G → Planes R m → ℂ) {ε : ℝ} (he : 0 ≤ ε)
    (hb : ∀ z y r, ‖b z y r-1‖ ≤ ε)
    {w : ℕ} (hw : 28 ≤ w) (h : ∀ z y j i, |a z y j i| ≤ π / 2^w)
    (hl : (m:ℝ) * ((C:ℝ)+1) * k * (π^2 / 4^w) ≤ L/2)
    (hn : ∀ z y r, ‖b z y r‖ ≤ 1) (x y : G) :
    ‖Represent.mixed (fun z y => perturbed F (a z y) L (b z y)) x y - 1‖ ≤
      2*ε + 2*eta k m L := by
  have hh : (∑ _ : G, (1:ℂ)) / Fintype.card G = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one,div_self (by exact_mod_cast Fintype.card_pos.ne')]
  conv_lhs => arg 1; rhs; rw [← hh]
  exact average_difference (f:=fun z => shared (perturbed F (a z y) L (b z y)) x)
    (g:=fun _ => 1) (fun z => shared_near F (a z y) L (b z y) he (hb z y) hw
      (h z y) hl (perturbed_norm F _ L _ (hn z y)) x)

theorem perturbed_tail (F : Seed.Family k C R) (a : Fin m → (Fin k ⊕ R) → ℝ)
    (L : ℝ) (b : Planes R m → ℂ) (hb : ∀ r, ‖b r‖ ≤ 1) (S : Finset G) :
    ∑ s, ∑ u ∈ univ \ S, ‖Product.coeff (perturbed F a L b s) u‖^2 ≤
      ∑ s ∈ Mask.transcripts F m L, ∑ u ∈ univ \ S, ‖Product.coeff (Mask.data F a s) u‖^2 := by
  let f := fun s => ∑ u ∈ univ \ S, ‖Product.coeff (perturbed F a L b s) u‖^2
  have he : ∑ s ∈ Mask.transcripts F m L, f s = ∑ s, f s := by
    refine sum_subset (subset_univ _) ?_
    intro s _ hs
    simp only [Mask.transcripts,mem_filter,mem_univ,true_and] at hs
    simp [f,perturbed,hs,Product.coeff]
  rw [← he]
  refine sum_le_sum fun s hs => sum_le_sum fun u _ => ?_
  let d := fun r => b r * amplitude (Mask.right a) (Mask.right (F.guess s)) r
  have hfun : perturbed F a L b s =
      masked (Mask.data F a s) (Mask.translate F) d := by
    funext x
    simp only [Mask.transcripts,mem_filter,mem_univ,true_and] at hs
    rw [perturbed,if_pos hs,masked]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    unfold Family.twist d
    rw [mul_left_comm (Mask.data F a s (x+Mask.translate F r))]
    exact congrArg (b r * ·) (Mask.amplitude_split a (F.guess s) (x+Mask.translate F r) r)
  rw [hfun]
  exact pow_le_pow_left₀ (norm_nonneg _) (coeff_masked _ _ (mask:=d)
    (fun r => by unfold d; rw [norm_mul,Mask.amplitude_unit,mul_one]; exact hb r) _) _

theorem perturbed_spectral (C : ℕ) {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    ∃ (α₀ : ℝ) (w₀ : ℕ), 0 < α₀ ∧ ∀ {α : ℝ}, α ≤ α₀ → ∀ {w : ℕ}, w₀ ≤ w →
      ∀ {k m N : ℕ} {R : Type} [Fintype R] [DecidableEq R]
        (F : Seed.Family k C R) (a : Fin m → (Fin k ⊕ R) → ℝ)
        (b : Planes R m → ℂ), k*m = 2*N → (∀ j i, |a j i| ≤ π/2^w) → (∀ r, ‖b r‖ ≤ 1) →
      ∑ s, ∑ u ∈ univ \ Mask.sparse m (Fin k) t (ρ*N),
        ‖Product.coeff (perturbed F a (α*N) b s) u‖^2 ≤ Real.exp (-(ρ*t^2/80)*N) := by
  obtain ⟨α₀,w₀,hα,h⟩ := Mask.joint_constants C ht hρ
  refine ⟨α₀,w₀,hα,?_⟩
  intro α ha w hw k m N R _ _ F a b hn ht' hb
  exact (perturbed_tail F a _ b hb _).trans (h ha hw F a hn ht')

theorem positive_mixed {J : Type} [Fintype J] (f : G → G → J → G → ℂ) (y : G) :
    Positive (fun x => Represent.mixed f x y) :=
  positive_average (f:=fun z => shared (f z y)) (fun _ => positive_shared _)

end UnitaryQFT.Product.Transfer
