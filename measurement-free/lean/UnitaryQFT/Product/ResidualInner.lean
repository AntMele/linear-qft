import UnitaryQFT.Product.MaskTranslates
import UnitaryQFT.Product.ResidualEnergy

/-! The inner mask from Appendix G. Its accepted amplitudes have
a common mean, and their autocorrelation has a small Fourier tail
even after we sum over all accepted transcripts. -/
noncomputable section
namespace UnitaryQFT.Product.Residual
open LinearQFT Finset Seed Mask
open scoped Real Classical ComplexConjugate

variable {k C m N w : ℕ} {R : Type} [Fintype R] [DecidableEq R]
  (B : Planes R m → Grid (2^m) (Fin k))
  (F : Seed.Family k C R) (a : Fin m → (Fin k ⊕ R) → ℝ)

def inner (L : ℝ) :=
  shared (fun s x => F.accepted a (maskEquiv B) L x s)

theorem inner_uniform {L : ℝ} (hw : 28 ≤ w) (h : ∀ j i, |a j i| ≤ π / 2^w)
    (hl : (m:ℝ) * ((C:ℝ)+1) * k * (π^2 / 4^w) ≤ L/2)
    (hn : ∀ t, ∑ s, ‖F.accepted a (maskEquiv B) L t s‖^2 ≤ 1) (x : Grid (2^m) (Fin k)) :
    ‖inner B F a L x - 1‖ ≤ 2*eta k m L := by
  unfold inner shared ac
  rw [← sum_div,sum_comm]
  exact F.uniform a (maskEquiv B) hw h hl hn (Equiv.addRight x)

theorem inner_tail (L : ℝ) (S : Finset (Grid (2^m) (Fin k))) :
    Product.tail S (inner B F a L) ≤
      ∑ s ∈ transcripts F m L, ∑ u ∈ univ \ S, ‖Product.coeff (data F a s) u‖^2 := by
  rw [inner,tail_shared]
  let f := fun s => ∑ u ∈ univ \ S,
    ‖Product.coeff (fun x => F.accepted a (maskEquiv B) L x s) u‖^2
  have he : ∑ s ∈ transcripts F m L, f s = ∑ s, f s := by
    refine sum_subset (subset_univ _) ?_
    intro s _ hs
    simp [f,accepted_eq,hs,Product.coeff]
  rw [← he]
  refine sum_le_sum fun s hs => sum_le_sum fun u _ => ?_
  have hfun : (fun x => F.accepted a (maskEquiv B) L x s) =
      masked (data F a s) B (amplitude (right a) (right (F.guess s))) := by
    funext x
    rw [accepted_eq,if_pos hs]
    rfl
  rw [hfun]
  exact pow_le_pow_left₀ (norm_nonneg _) (coeff_masked _ _
    (fun r => (amplitude_unit _ _ r).le) _) _

theorem inner_spectral (C : ℕ) {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    ∃ (α₀ : ℝ) (w₀ : ℕ), 0 < α₀ ∧ ∀ {α : ℝ}, α ≤ α₀ → ∀ {w : ℕ}, w₀ ≤ w →
      ∀ {k m N : ℕ} {R : Type} [Fintype R] [DecidableEq R]
        (B : Planes R m → Grid (2^m) (Fin k)) (F : Seed.Family k C R)
        (a : Fin m → (Fin k ⊕ R) → ℝ), k*m = 2*N → (∀ j i, |a j i| ≤ π/2^w) →
      Product.tail (sparse m (Fin k) t (ρ*N)) (inner B F a (α*N)) ≤
        Real.exp (-(ρ*t^2/80)*N) := by
  obtain ⟨α₀,w₀,hα,h⟩ := joint_constants C ht hρ
  refine ⟨α₀,w₀,hα,?_⟩
  intro α ha w hw k m N R _ _ B F a hn hb
  exact (inner_tail B F a _ _).trans (h ha hw F a hn hb)

end UnitaryQFT.Product.Residual
