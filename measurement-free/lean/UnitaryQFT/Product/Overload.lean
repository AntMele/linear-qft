import UnitaryQFT.Product.Retained

/-! The two applications of mixing in Appendix H.  U and W count
sender positions with their degrees included. V counts overloaded
receivers and Y counts overloaded or active receivers. -/
noncomputable section
namespace UnitaryQFT.Product.Shear
open Finset Matrix

private theorem overloaded {N V T Φ g : ℝ} (hN : 0 < N) (hV : 0 ≤ V)
    (hT : 0 < T) (hΦ : 2*Φ ≤ T*N)
    {U : Fin 5 → ℝ} (hu : ∀ i, 0 ≤ U i) (hs : ∑ i, U i = Φ)
    (hm : T * V ≤ ∑ i, (U i * V / N + g * √(U i*V))) :
    T^2*V ≤ 20*g^2*Φ := by
  have hp : 0 ≤ Φ := hs ▸ sum_nonneg (fun i _ => hu i)
  by_cases hv : V = 0
  · rw [hv,mul_zero]
    positivity
  have ht : Φ*V/N ≤ T*V/2 := by
    apply (div_le_iff₀ hN).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hΦ hV]
  rw [sum_add_distrib,← sum_div,← sum_mul,hs,← mul_sum] at hm
  have hb : T*V/2 ≤ g * ∑ i, √(U i*V) := by linarith
  have hsq := pow_le_pow_left₀ (by positivity) hb 2
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 5 => (1:ℝ))
    (fun i => √(U i*V))
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,mul_one,Real.sq_sqrt (mul_nonneg (hu _) hV)] at hcs
  rw [← sum_mul,hs] at hcs
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hV (Ne.symm hv))
  nlinarith only [hsq,mul_le_mul_of_nonneg_left hcs (sq_nonneg g)]

private theorem reaches {N Y W g : ℝ} (hN : 0 < N) (hY : 0 ≤ Y) (hW : 0 ≤ W)
    (hy : 8*Y ≤ N) (hm : W/4 ≤ W*Y/N + g*√(W*Y)) :
    W ≤ 64*g^2*Y := by
  by_cases hw : W = 0
  · rw [hw]
    positivity
  have ht : W*Y/N ≤ W/8 := by
    apply (div_le_iff₀ hN).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hy hW]
  have hb : W/8 ≤ g * √(W*Y) := by linarith
  have hsq := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hW hY)] at hsq
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hW (Ne.symm hw))
  nlinarith only [hsq]

/-- The five graph counts give the single-check estimate without
assuming independence between the two orientations of the graph. -/
theorem count_bound {N V Y T Φ g a Z : ℝ} (hN : 0 < N) (hV : 0 ≤ V)
    (hT : 0 < T) (ha : 0 ≤ a) (hY : 0 ≤ Y)
    (hΦ : 2*Φ ≤ T*N) (hy : 8*(T^2*Z + 20*g^2*Φ) ≤ T^2*N)
    (huge : 12800*a*g^4 ≤ T^2)
    {U W : Fin 5 → ℝ} (hu : ∀ i, 0 ≤ U i) (hw : ∀ i, 0 ≤ W i)
    (hs : ∑ i, U i = Φ)
    (hm : T * V ≤ ∑ i, (U i * V / N + g * √(U i*V)))
    (hZ : Y ≤ Z+V)
    (hm' : ∀ i, W i/4 ≤ W i*Y/N + g*√(W i*Y))
    (hrs : ∀ i, U i ≤ a*W i) : Φ ≤ 640*a*g^2*Z := by
  have ho := overloaded hN hV hT hΦ hu hs hm
  have hov : T^2*Y ≤ T^2*Z + 20*g^2*Φ := by
    nlinarith only [ho,mul_le_mul_of_nonneg_left hZ (sq_nonneg T)]
  have he : 8*Y ≤ N := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hT)
    nlinarith only [hov,hy]
  have hf : Φ ≤ 320*a*g^2*Y := by
    have hc : ∀ i, U i ≤ a*(64*g^2*Y) :=
      fun i => (hrs i).trans (mul_le_mul_of_nonneg_left (reaches hN hY (hw i) he (hm' i)) ha)
    have h := Finset.sum_le_sum (s := univ) (fun i _ => hc i)
    rw [hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    norm_num at h
    nlinarith only [h]
  have hp : 0 ≤ Φ := hs ▸ sum_nonneg (fun i _ => hu i)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hT)
  nlinarith only [mul_le_mul_of_nonneg_left hf (sq_nonneg T),
    mul_le_mul_of_nonneg_left hov (show 0 ≤ a*g^2 by positivity),
    mul_le_mul_of_nonneg_right huge hp]

/-- It suffices to realize the two incidence estimates for each
solution of one sparse check. The restrictions on t are the two
parts of the choice of μ in Appendix H, with denominators cleared. -/
theorem single_of_incidence {M : ℕ} {R K : Type} [Fintype R] [Fintype K]
    (w : Grid M R → ℕ) (W : Grid M K → ℕ) (D : Matrix R R (ZMod M)) (F : Matrix R K (ZMod M))
    {N T g a b t : ℕ} (hN : 0 < N) (hT : 0 < T) (hb : 0 < b)
    (ht : 2*(b^2*t) ≤ T*N) (ht' : 8*(T^2*t + 20*g^2*(b^2*t)) ≤ T^2*N)
    (huge : 12800*a*g^4 ≤ T^2)
    (incidence : ∀ x q z, w x + W q + w z ≤ t → D *ᵥ x + F *ᵥ q + z = 0 →
      ∃ (V Y : ℝ) (U H : Fin 5 → ℝ), 0 ≤ V ∧ 0 ≤ Y ∧
        (∀ i, 0 ≤ U i) ∧ (∀ i, 0 ≤ H i) ∧
        (∑ i, U i) = ((b^2*w x + b*W q : ℕ) : ℝ) ∧
        T * V ≤ (∑ i, (U i * V / N + g * √(U i*V))) ∧ Y ≤ w z+V ∧
        (∀ i, H i/4 ≤ H i*Y/N + g*√(H i*Y)) ∧ (∀ i, U i ≤ a*H i)) :
    singleBound w W D F b (640*a*g^2) t := by
  intro x q z hs hz
  obtain ⟨V,Y,U,H,hV,hY,hu,hw,he,hm,hZ,hm',hrs⟩ := incidence x q z hs hz
  have hp : b^2*w x + b*W q ≤ b^2*t := by
    have e : b*W q ≤ b^2*W q := Nat.mul_le_mul_right _ (by nlinarith)
    exact (Nat.add_le_add_left e _).trans (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega))
  have hlo := (Nat.mul_le_mul_left 2 hp).trans ht
  have hhi := (Nat.mul_le_mul_left 8 (Nat.add_le_add
    (Nat.mul_le_mul_left (T^2) (show w z ≤ t by omega))
    (Nat.mul_le_mul_left (20*g^2) hp))).trans ht'
  have h := count_bound (Φ := ((b^2*w x + b*W q : ℕ) : ℝ)) (Z := w z) (N := N) (T := T) (a := a) (g := g)
    (by positivity) hV (by positivity) (by positivity) hY
    (by exact_mod_cast hlo) (by exact_mod_cast hhi) (by exact_mod_cast huge)
    hu hw he hm hZ hm' hrs
  exact_mod_cast h

end UnitaryQFT.Product.Shear
