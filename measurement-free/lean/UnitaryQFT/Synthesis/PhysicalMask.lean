import UnitaryQFT.Synthesis.TranscriptCutoff

/-! One family gives both the spectral estimates for the first mask
and the gate bounds for the mask translation, transcript decoder and acceptance test. -/
noncomputable section
namespace UnitaryQFT.Product.Residual
open LinearQFT LinearQFT.Circuit Finset Seed Mask
open Encoding hiding Bits
open scoped Real Classical ComplexConjugate

variable {k C m g : ℕ} {R : Type} [Fintype R] [DecidableEq R]
  (F : Seed.Family k C R)

theorem guess_gates (hr : Fintype.card R ≤ 4*k) (hd : Computes F.candidate (g*k)) (m : ℕ) :
    let b := (5+g)*k*m
    Alphabet (move (write (F.guess (m:=m)))) (9*b) b := by
  have ha : Computes (F.guess (m:=m)) (Fintype.card (Fin m)*(g*k)) := by
    refine Computes.assemble (fun j => ?_)
    have h : Projection (fun z : Planes R m => z j) := fun i => .inr ⟨(j,i),fun _ => rfl⟩
    exact hd.pre h
  have hw := copy_compute ha
  rw [width_array,width_array,width_bool,mul_one,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_fin] at hw
  apply Alphabet.of_gates
  apply hw.mono <;> nlinarith only [Nat.mul_le_mul_right m hr]

theorem physical_mask {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    ∃ (g : ℕ) (α : ℝ) (w₀ : ℕ), 0 < α ∧
      ∀ k : ℕ, 2 ≤ k → 20 ≤ Nat.clog 2 (Nat.clog 2 k) →
      ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (F : Seed.Family k 336 R),
        Fintype.card R ≤ 4*k ∧ ∀ m : ℕ, 0 < m →
        let B := fun x : R → Word m => Mask.translate F (planes x)
        Alphabet (move (shear B)) (g*k*m) (g*k*m) ∧
        Alphabet (move (unshear B)) (g*k*m) (g*k*m) ∧
        Alphabet (move (write (F.guess (m:=m)))) (g*k*m) (g*k*m) ∧
        (∀ L : ℝ, 0 ≤ L → Alphabet (move (write (Seed.reject F (m:=m) L))) (g*k*m) (g*k*m)) ∧
        ∀ {w N : ℕ}, w₀ ≤ w → k*m = 2*N →
        ∀ a : Fin m → (Fin k ⊕ R) → ℝ, (∀ j i, |a j i| ≤ π/2^w) →
        let b := inner (Mask.translate F) F a (α*N)
        (∀ x, ‖b x - 1‖ ≤ 2*eta k m (α*N)) ∧
        (∑ u, ‖Product.coeff b u‖ ≤ 1) ∧
        Product.tail (sparse m (Fin k) t (ρ*N)) b ≤ Real.exp (-(ρ*t^2/80)*N) := by
  obtain ⟨g,hg⟩ := voting_family
  obtain ⟨α,hα,h⟩ := mask_bounds 336 ht hρ
  obtain ⟨w₀,hw⟩ := h hα le_rfl
  refine ⟨9*(67400+g),α,w₀,hα,?_⟩
  intro k hk ht'
  obtain ⟨R,fr,dr,F,hr,hd⟩ := hg k hk ht'
  refine ⟨R,fr,dr,F,hr,?_⟩
  intro m hm
  obtain ⟨hu,hv⟩ := translate_gates F hm
  have hx := guess_gates F hr hd m
  have hs : 9*(200*(336+1)*k*m) ≤ 9*(67400+g)*k*m := by
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hs' : 200*(336+1)*k*m ≤ 9*(67400+g)*k*m := by omega
  refine ⟨(Alphabet.of_gates hu).mono hs hs', (Alphabet.of_gates hv).mono hs hs',
    hx.mono ?_ ?_,?_,fun h₁ h₂ a h₃ => hw h₁ F a h₂ h₃⟩
  · rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · intro L hl
    simpa only [mul_assoc] using reject_gates F hr hd hm L hl

end UnitaryQFT.Product.Residual
