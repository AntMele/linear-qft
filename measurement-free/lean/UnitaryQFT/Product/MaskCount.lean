import UnitaryQFT.Product.MaskPlane

/-! Appendix G. A finite generating function bounds the number
of accepted transcripts. The decoder need not be correct on the
accepted transcripts. We only use that the guessed error determines
the transcript, which holds even on decoding failures. -/
noncomputable section
namespace UnitaryQFT.Product.Mask
open LinearQFT Finset Seed
open scoped Real Classical

variable {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]

theorem generating (m : ℕ) (I : Type) [Fintype I] [DecidableEq I] (u : ℝ) :
    ∑ z : Planes I m, Real.exp (-u * Seed.weight z) =
      (Real.exp (-u) + 1)^(Fintype.card I*m) := by
  let f (b : Bool) := if b then Real.exp (-u) else 1
  have he (b : Bool) : Real.exp (-u * (if b then 1 else 0)) = f b := by
    cases b <;> simp [f]
  simp only [Seed.weight,mul_sum,Real.exp_sum,he]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (x : I → Bool) => ∏ i, f (x i))]
  simp only [← Fintype.prod_sum (fun (_ : I) (b : Bool) => f b),
    prod_const,card_univ,Fintype.card_fin,Fintype.sum_bool,pow_mul]
  rfl

theorem exp_count (S : Finset (Planes I m)) {L u : ℝ} (hu : 0 ≤ u)
    (hS : ∀ z ∈ S, Seed.weight z ≤ L) :
    (S.card : ℝ) ≤ Real.exp (u*L + (Fintype.card I:ℝ)*m*Real.exp (-u)) := by
  have hh : (S.card : ℝ)*Real.exp (-u*L) ≤
      Real.exp ((Fintype.card I:ℝ)*m*Real.exp (-u)) := by
    calc
      _ = ∑ _ ∈ S, Real.exp (-u*L) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ z ∈ S, Real.exp (-u*Seed.weight z) := by
        refine sum_le_sum fun z hz => Real.exp_le_exp.mpr ?_
        exact mul_le_mul_of_nonpos_left (hS z hz) (neg_nonpos.mpr hu)
      _ ≤ ∑ z : Planes I m, Real.exp (-u*Seed.weight z) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
      _ ≤ _ := by
        rw [generating,← Nat.cast_mul,Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at hh
  rw [Real.exp_add,mul_comm]
  exact hh

variable {k C : ℕ} {R : Type} [Fintype R] [DecidableEq R]
  (F : Seed.Family k C R)

def transcripts (m : ℕ) (L : ℝ) : Finset (Planes R m) :=
  univ.filter (fun s => Seed.weight (F.guess s) ≤ L)

theorem transcript_count {N : ℕ} {α u : ℝ} (hu : 0 ≤ u) (hN : k*m = 2*N) :
    ((transcripts F m (α*N)).card : ℝ) ≤
      Real.exp ((u*α + 2*(C+1:ℝ)*Real.exp (-u))*N) := by
  have hi : Function.Injective (F.guess (m:=m)) :=
    Function.LeftInverse.injective F.transcript_guess
  have hc : (Fintype.card (Fin k ⊕ R) : ℝ)*m ≤ 2*(C+1:ℝ)*N := by
    have h : Fintype.card (Fin k ⊕ R)*m ≤ 2*(C+1)*N := by
      rw [Fintype.card_sum,Fintype.card_fin]
      calc
        _ ≤ (k+C*k)*m := Nat.mul_le_mul_right _ (Nat.add_le_add_left F.size _)
        _ = (C+1)*(k*m) := by ring
        _ = _ := by rw [hN]; ring
    exact_mod_cast h
  rw [← card_image_of_injective (transcripts F m (α*N)) hi]
  apply le_trans (exp_count _ hu (L:=α*N) ?_)
  · rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hc (Real.exp_pos (-u)).le]
  · intro z hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hs).2

/-- For any desired rate δ, one positive cutoff works at every
word width and for every message length. -/
theorem count_constants (C : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {α : ℝ}, α ≤ α₀ →
    ∀ {k m N : ℕ} {R : Type} [Fintype R] [DecidableEq R] (F : Seed.Family k C R),
    k*m = 2*N → ((transcripts F m (α*N)).card : ℝ) ≤ Real.exp (δ*N) := by
  let u := 4*(C+1:ℝ)/δ
  have hu : 0 < u := by unfold u; positivity
  have hh : 2*(C+1:ℝ)*Real.exp (-u) ≤ δ/2 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    calc
      _ = δ/2 * u := by unfold u; field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u]) (by positivity)
  refine ⟨δ/2/u,by positivity,?_⟩
  intro α hα k m N R _ _ F hN
  apply (transcript_count F hu.le hN).trans
  rw [Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith [(le_div_iff₀ hu).mp hα]

end UnitaryQFT.Product.Mask
