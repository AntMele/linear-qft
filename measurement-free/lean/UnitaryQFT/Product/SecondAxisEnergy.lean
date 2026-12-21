import UnitaryQFT.Product.SecondAxisFactor

/-! The second-axis branch is a product of one data phase and two
translated inner correlations. We divide the spectral budgets between
these three factors before summing over accepted transcripts. -/
noncomputable section
namespace UnitaryQFT.Product.SecondAxis
open LinearQFT Finset Seed Residual
open scoped Classical ComplexConjugate Real
variable {k C m N : ℕ} {R : Type} [Fintype R] [DecidableEq R]
local notation "G" => Grid (2^m) (Fin k)
local notation "P" => Planes R m

theorem sparse_mono {I : Type} [Fintype I] {t r t' r' : ℝ} (ht : t ≤ t') (hr : r ≤ r') :
    Mask.sparse m I t r ⊆ Mask.sparse m I t' r' := by
  intro x hx
  have hw : Mask.weight t' x ≤ Mask.weight t x := by
    refine card_le_card fun z hz => ?_
    exact mem_filter.mpr ⟨mem_univ _,ht.trans (mem_filter.mp hz).2⟩
  exact mem_filter.mpr ⟨mem_univ _,(Nat.cast_le.mpr hw).trans ((mem_filter.mp hx).2.trans hr)⟩

theorem tail_mono {S T : Finset G} (h : S ⊆ T) (b : G → ℂ) : tail T b ≤ tail S b := by
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hx => mem_sdiff.mpr ⟨mem_univ _,fun ha => (mem_sdiff.mp hx).2 (h ha)⟩)
    (fun _ _ _ => norm_nonneg _)

theorem energy_mono {S T : Finset G} (h : S ⊆ T) (b : G → ℂ) : energy T b ≤ energy S b := by
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hx => mem_sdiff.mpr ⟨mem_univ _,fun ha => (mem_sdiff.mp hx).2 (h ha)⟩)
    (fun _ _ _ => sq_nonneg _)

def rate (t ρ : ℝ) := (ρ/2/2)*(t/2/2)^2/80

variable (F : Seed.Family k C R)
    (a : Grid (2^m) (Fin k) → Grid (2^m) (Fin k) → Fin m → (Fin k ⊕ R) → ℝ)
    (b : Grid (2^m) (Fin k) → Planes R m → ℂ)
    (d : Grid (2^m) (Fin k) → Fin m → Fin k → ℝ)

omit [DecidableEq R] in
theorem branch_energy {t ρ A : ℝ} (ht : 0 ≤ t) (hρ : 0 ≤ ρ) (hN : k*m = 2*N)
    (h : Compatible a d) (hd : ∀ x j i, |d x j i| ≤ A)
    (hsmall : 4*(2*A)^2 ≤ 3/8*(ρ/2/2)*(t/2/2)^2)
    (hb : ∀ r, ∑ u, ‖coeff (fun z => b z r) u‖ ≤ 1)
    (htail : ∀ r, tail (Mask.sparse m (Fin k) (t/2/2) ((ρ/2/2)*N)) (fun z => b z r)
      ≤ Real.exp (-rate t ρ*N)) (z w x : G) (s r q : P) :
    energy (Mask.sparse m (Fin k) t (ρ*N)) (branch F a b z w x s r q) ≤
      3 * Real.exp (-rate t ρ*N) := by
  rw [branch_eq F a b d h,energy_unit _ _ _ (by
    rw [norm_mul,Complex.norm_conj,constant_norm,constant_norm,one_mul])]
  let θ := d (w+x+Mask.translate F r) - d (w+Mask.translate F q)
  let e : Planes (Fin k) m := fun _ _ => false
  let f := Mask.planeSignal θ e
  have hf : ∑ u, ‖coeff f u‖^2 ≤ 1 := by
    rw [show f = _ from funext (Mask.amplitude_eq θ e)]
    exact (Mask.coeff_total _ _ _).le
  have hθ (j i) : |θ j i| ≤ 2*A := by
    change |d _ j i - d _ j i| ≤ 2*A
    exact (abs_sub _ _).trans ((add_le_add (hd _ _ _) (hd _ _ _)).trans_eq (two_mul A).symm)
  have he : Seed.weight e ≤ 0*(N:ℝ) := by simp [Seed.weight,e]
  have hdata : energy (Mask.sparse m (Fin k) (t/2/2) (ρ*N/2/2)) f ≤
      Real.exp (-rate t ρ*N) := by
    rw [show ρ*N/2/2 = ρ/2/2*N by ring]
    refine (Mask.plane_tail θ e (by positivity) (by simpa using hN) hθ he
      (by simpa using hsmall)).trans ?_
    rw [Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold rate
    linarith [show 0 ≤ ρ/2/2*(t/2/2)^2 by positivity]
  refine (Residual.combine z hf (hb r) (hb q) t (ρ*N)).trans ?_
  have hq := (tail_mono (sparse_mono (by linarith : t/2/2 ≤ t/2)
    (by nlinarith : ρ/2/2*N ≤ ρ*N/2)) _).trans (htail q)
  have hr := htail r
  rw [show ρ/2/2*N = ρ*N/2/2 by ring] at hr
  exact (add_le_add (add_le_add hdata hr) hq).trans_eq (by ring)

end UnitaryQFT.Product.SecondAxis
