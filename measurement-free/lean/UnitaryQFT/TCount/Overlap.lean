import UnitaryQFT.TCount.Contraction

/-! A fourth moment of the target bounds the fidelity on each run. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

variable {A J : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype J] {k : ℕ}

def hits (w v : Ket A) : ℝ := ‖star w ⬝ᵥ v‖^2

omit [DecidableEq A] [Nonempty A] in
theorem hit_bound {w : Ket A} (hw : len w = 1) (v : Ket A) :
    hits w v ≤ len v ^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa [hw] using cauchy w v

namespace Frame
variable {F : Frame A J}

theorem Prepared.fourth {v w : Ket A} (h : F.Prepared k v)
    {s : ℝ} (hm : ∑ j, F.r w j ^ 4 ≤ (Fintype.card A:ℝ) * Real.exp (-s)) :
    hits w v ^ 4 ≤ (len v ^ 2)^4 * (2^k * Real.exp (-s)) := by
  classical
  let L := F.supp v
  let N := (Fintype.card A:ℝ)
  let p := len v ^ 2
  have hn : 0 < N := by unfold N; positivity
  have hc : (L.card:ℝ) ≤ N * 2^k := by unfold L N; exact_mod_cast h.support
  have he : N * hits w v = ∑ j ∈ L, F.r w j * F.r v j := by
    unfold N hits; rw [← F.overlap]
    symm; apply sum_subset (subset_univ _)
    intro j _ hj
    have hh : F.r v j = 0 := by simpa [L] using hj
    rw [hh,mul_zero]
  have h₁ : (N * hits w v)^2 ≤ (∑ j ∈ L, F.r w j ^ 2) * (N * p^2) := by
    rw [he]
    apply (sum_mul_sq_le_sq_mul_sq L _ _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show N*p^2 = ∑ j, F.r v j ^2 from (F.parseval _).symm]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have h₂ : (∑ j ∈ L, F.r w j ^2)^2 ≤ (N * 2^k) * (N * Real.exp (-s)) := by
    have hcau := sum_mul_sq_le_sq_mul_sq L (fun _ => (1:ℝ)) (fun j => F.r w j^2)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,← pow_mul,show 2*2=4 by decide] at hcau
    apply hcau.trans
    apply mul_le_mul hc _ (by positivity) (by positivity)
    refine le_trans ?_ hm
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  apply le_of_mul_le_mul_left _ (show 0<N^4 by positivity)
  calc
    _ = ((N * hits w v)^2)^2 := by ring
    _ ≤ ((∑ j ∈ L, F.r w j ^ 2) * (N * p^2))^2 := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ ≤ ((N * 2^k) * (N * Real.exp (-s))) * (N*p^2)^2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
    _ = _ := by unfold p; ring

theorem Prepared.linear {v w : Ket A} (h : F.Prepared k v) (hw : len w = 1)
    {s : ℝ} (hm : ∑ j, F.r w j ^ 4 ≤ (Fintype.card A:ℝ) * Real.exp (-s)) :
    s * hits w v ≤ (k + 4:ℝ) * len v ^ 2 := by
  have he : (2:ℝ)^k ≤ Real.exp k := by
    simpa [← Real.exp_nat_mul] using
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) k
  have hh : hits w v * Real.exp ((s-k)/4) ≤ len v ^ 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (sq_nonneg _)
    rw [mul_pow,← Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_right (h.fourth hm) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le) (Real.exp_pos _).le)
      (by positivity)).trans ?_
    rw [← Real.exp_add,← Real.exp_add]
    norm_num
    rw [show (k:ℝ) + -s + 4 * ((s-k)/4) = 0 by ring,Real.exp_zero,mul_one]
  have hl := (mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((s-k)/4))
    (show 0 ≤ hits w v by unfold hits; positivity)).trans hh
  have hu := mul_le_mul_of_nonneg_left (hit_bound hw v) (Nat.cast_nonneg (α:=ℝ) k)
  have hp : 0 ≤ hits w v := sq_nonneg _
  linarith
end Frame
