import UnitaryQFT.Product.MaskLinear
import UnitaryQFT.Encoding.Shear

/-! The reversible implementation of the translation uses the
transpose circuit supplied by the same decoder family. -/
noncomputable section
namespace UnitaryQFT.Product.Mask
open LinearQFT LinearQFT.Circuit Finset Seed Encoding
open scoped Real Classical ComplexConjugate

variable {k C m : ℕ} {R : Type} [Fintype R] [DecidableEq R]
  (F : Seed.Family k C R)

omit [DecidableEq R] in
theorem translate_words (x : R → Word m) :
    translate F (planes x) = applyWords (Matrix.transpose F.check) x := by
  unfold translate
  rw [decode_planes]
  rfl

theorem translate_gates (hm : 0 < m) :
    let b := 200*(C+1)*k*m
    Gates 3 (move (shear (fun x : R → Word m => translate F (planes x)))) b b ∧
    Gates 3 (move (unshear (fun x : R → Word m => translate F (planes x)))) b b := by
  simp only [translate_words]
  obtain ⟨h₁,h₂⟩ := network_gates F.cost.2 m
  have hh : shearBudget m (C*k) (Fintype.card (Fin k)) ≤ 200*(C+1)*k*m := by
    rw [shearBudget,addBudget,Fintype.card_fin]
    have hk := F.positive
    have hm' : m ≤ k*m := Nat.le_mul_of_pos_left _ hk
    have hk' : k ≤ k*m := Nat.le_mul_of_pos_right _ hm
    have hc : C*k ≤ C*k*m := Nat.le_mul_of_pos_right _ hm
    have hp : 1 ≤ m := hm
    linarith [Nat.zero_le (C*k*m)]
  exact ⟨h₁.mono hh hh,h₂.mono hh hh⟩

theorem width_for_cutoff (C : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, 28 ≤ w ∧ ∀ {k m N : ℕ}, k*m = 2*N →
      (m:ℝ) * ((C:ℝ)+1) * k * (π^2 / 4^w) ≤ α*N/2 := by
  obtain ⟨w₁,h₁⟩ := pow_unbounded_of_one_lt (4*((C:ℝ)+1)*π^2/α) (by norm_num : (1:ℝ)<4)
  refine ⟨max 28 w₁,fun w hw => ⟨(le_max_left _ _).trans hw,?_⟩⟩
  intro k m N hN
  have hi := (div_lt_iff₀ hα).mp
    (h₁.trans_le (pow_le_pow_right₀ (by norm_num) ((le_max_right _ _).trans hw)))
  have he : (k:ℝ)*m = 2*N := by exact_mod_cast hN
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ = (4*((C:ℝ)+1)*π^2) * (N/2:ℝ) := by
      linear_combination ((C:ℝ)+1)*π^2*he
    _ ≤ _ := (mul_le_mul_of_nonneg_right hi.le (by positivity : 0 ≤ (N/2:ℝ))).trans_eq (by ring)

/-- The mask that achieves the spectral and uniform estimates is
the integer transpose implemented by 'translate_gates'. Both estimates
hold simultaneously for all word widths and all sufficiently small
per-bit angles. -/
theorem mask_exists {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    ∃ (C : ℕ) (α : ℝ) (w₀ : ℕ), 0 < α ∧ ∀ k : ℕ, 0 < k →
    ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (F : Seed.Family k C R),
    ∀ {w m N : ℕ}, w₀ ≤ w → k*m = 2*N →
      ∀ a : Fin m → (Fin k ⊕ R) → ℝ, (∀ j i, |a j i| ≤ π/2^w) →
      (∑ s ∈ transcripts F m (α*N), ∑ x ∈ univ \ sparse m (Fin k) t (ρ*N),
        ‖Product.coeff (data F a s) x‖^2 ≤ Real.exp (-(ρ*t^2/80)*N)) ∧
      ∀ e : Grid (2^m) (Fin k) ≃ Grid (2^m) (Fin k),
      ‖(∑ y, ∑ s, F.accepted a (maskEquiv (translate F)) (α*N) (e y) s *
        conj (F.accepted a (maskEquiv (translate F)) (α*N) y s)) /
        (Fintype.card (Grid (2^m) (Fin k)) : ℂ) - 1‖ ≤ 2*eta k m (α*N) := by
  obtain ⟨C,hC⟩ := family_exists
  obtain ⟨α,w₁,hα,h₁⟩ := joint_constants C ht hρ
  obtain ⟨w₂,h₂⟩ := width_for_cutoff C hα
  refine ⟨C,α,max w₁ w₂,hα,fun k hk => ?_⟩
  obtain ⟨R,iR,⟨F⟩⟩ := hC k hk
  refine ⟨R,iR,Classical.typeDecidableEq _,F,?_⟩
  intro w m N hw hn a ha
  obtain ⟨hwe,hce⟩ := h₂ w ((le_max_right _ _).trans hw)
  exact ⟨h₁ le_rfl ((le_max_left _ _).trans hw) F a hn ha,uniform_linear F a hwe ha (hce hn)⟩

end UnitaryQFT.Product.Mask
