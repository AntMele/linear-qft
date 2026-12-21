import UnitaryQFT.Product.MaskCount
import UnitaryQFT.Shifts.SeedUniform

/-! Appendix G. A single truncation width and acceptance cutoff
control the sum of the spectral tails over all accepted transcripts.
The constants are independent of the number and width of the words. -/
noncomputable section
namespace UnitaryQFT.Product.Mask
open LinearQFT Finset Seed
open scoped Real Classical

variable {k C m N : ℕ} {R : Type} [Fintype R] [DecidableEq R]
  (F : Seed.Family k C R) (a : Fin m → (Fin k ⊕ R) → ℝ)

def data (s : Planes R m) := planeSignal (left a) (left (F.guess s))

theorem data_tail {t ρ A α : ℝ} (ht : 0 ≤ t) (hN : k*m = 2*N)
    (ha : ∀ j i, |a j i| ≤ A) (hsmall : 4*A^2 + α ≤ 3/8 * ρ*t^2)
    {s : Planes R m} (hs : s ∈ transcripts F m (α*N)) :
    ∑ x ∈ univ \ sparse m (Fin k) t (ρ*N), ‖Product.coeff (data F a s) x‖^2 ≤
      Real.exp (-(ρ*t^2/40)*N) :=
  plane_tail _ _ ht (by simpa using hN) (fun j i => ha j (.inl i))
    ((weight_left _).trans (mem_filter.mp hs).2) hsmall

theorem summed_tail {t ρ A α : ℝ} (ht : 0 ≤ t) (hN : k*m = 2*N)
    (ha : ∀ j i, |a j i| ≤ A) (hsmall : 4*A^2 + α ≤ 3/8 * ρ*t^2)
    (hcount : ((transcripts F m (α*N)).card : ℝ) ≤ Real.exp (ρ*t^2/80*N)) :
    ∑ s ∈ transcripts F m (α*N), ∑ x ∈ univ \ sparse m (Fin k) t (ρ*N),
      ‖Product.coeff (data F a s) x‖^2 ≤ Real.exp (-(ρ*t^2/80)*N) := by
  refine (sum_le_sum (fun s hs => data_tail F a ht hN ha hsmall hs)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem joint_constants (C : ℕ) {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    ∃ (α₀ : ℝ) (w₀ : ℕ), 0 < α₀ ∧ ∀ {α : ℝ}, α ≤ α₀ → ∀ {w : ℕ}, w₀ ≤ w →
      ∀ {k m N : ℕ} {R : Type} [Fintype R] [DecidableEq R]
        (F : Seed.Family k C R) (a : Fin m → (Fin k ⊕ R) → ℝ),
      k*m = 2*N → (∀ j i, |a j i| ≤ π/2^w) →
      ∑ s ∈ transcripts F m (α*N), ∑ x ∈ univ \ sparse m (Fin k) t (ρ*N),
        ‖Product.coeff (data F a s) x‖^2 ≤ Real.exp (-(ρ*t^2/80)*N) := by
  obtain ⟨β,hβ,hc⟩ := count_constants C (by positivity : 0 < ρ*t^2/80)
  let γ := 3/16*ρ*t^2
  have hγ : 0 < γ := by unfold γ; positivity
  obtain ⟨w₀,hw₀⟩ := pow_unbounded_of_one_lt (4*π^2/γ) (by norm_num : (1:ℝ)<4)
  refine ⟨min γ β,w₀,lt_min hγ hβ,?_⟩
  intro α hα w hw k m N R _ _ F a hN ha
  apply summed_tail F a ht.le hN ha _ (hc (hα.trans (min_le_right _ _)) F hN)
  have hb : 4*(π/(2:ℝ)^w)^2 ≤ γ := by
    rw [div_pow,← pow_mul,Nat.mul_comm w,pow_mul,← mul_div_assoc]
    norm_num
    rw [div_le_iff₀ (by positivity)]
    exact ((div_lt_iff₀ hγ).mp
      (hw₀.trans_le (pow_le_pow_right₀ (by norm_num) hw))).le.trans_eq (mul_comm _ _)
  have hαγ : α ≤ γ := hα.trans (min_le_left _ _)
  unfold γ at hb hαγ
  linarith only [hb,hαγ]

end UnitaryQFT.Product.Mask
