import UnitaryQFT.Product.Designed

/-! Deduce the simultaneous subset bound from an energy bound on
centered vectors. Only the sender indicator needs centering. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Net
open Finset
open scoped Classical
variable {M p b g : ℕ} [NeZero p] {I C : Type} [Fintype I]
  (G : Net p b I C)

def act (i : Fin 5) (x : I × ZMod p → ℝ) (v : I × ZMod p) :=
  ∑ j : Fin (degree b i), x (G.lift ⟨i,j⟩ v)

def spectral (g : ℕ) : Prop :=
  ∀ (i : Fin 5) (x : I × ZMod p → ℝ), ∑ u, x u = 0 →
    ∑ v, (G.act i x v)^2 ≤ (g:ℝ)^2*degree b i * ∑ u, (x u)^2

variable {X : Type} [Fintype X]

def centered (U : Finset X) (x : X) : ℝ :=
  (if x ∈ U then 1 else 0) - (U.card:ℝ)/Fintype.card X

theorem centered_sum [Nonempty X] (U : Finset X) : ∑ x, centered U x = 0 := by
  have hn : (Fintype.card X:ℝ) ≠ 0 := by positivity
  simp only [centered,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_boole]
  simp
  field_simp
  ring

theorem centered_energy [Nonempty X] (U : Finset X) : ∑ x, (centered U x)^2 ≤ U.card := by
  let c := (U.card:ℝ)/Fintype.card X
  have he (x : X) : (centered U x)^2 =
      (if x ∈ U then 1 else 0) - (if x ∈ U then c else 0) - c*centered U x := by
    change ((if x ∈ U then 1 else 0)-c)^2 = _ - c*((if x ∈ U then 1 else 0)-c)
    split <;> ring
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum,centered_sum,mul_zero,sub_zero,sum_sub_distrib,
    ← sum_filter,← sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  exact sub_le_self _ (by unfold c; positivity)

theorem discrepancy (i : Fin 5) (U V : Finset (I × ZMod p)) :
    ∑ v ∈ V, G.act i (centered U) v =
      (G.edges i U V:ℝ) - ((degree b i * U.card:ℕ):ℝ)*V.card/Fintype.card (I × ZMod p) := by
  simp only [act,centered,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    edges,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_mul]
  ring_nf

theorem mix_of_spectral [Nonempty I] (h : G.spectral g) : G.Mix g := by
  intro i U V
  have hs := h i (centered U) (centered_sum U)
  have he := hs.trans (mul_le_mul_of_nonneg_left (centered_energy U) (by positivity))
  have hl := (sum_le_sum_of_subset_of_nonneg (subset_univ V) (fun _ _ _ =>
    sq_nonneg (G.act i (centered U) _))).trans he
  have hc := sum_mul_sq_le_sq_mul_sq V (G.act i (centered U)) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul] at hc
  have hu := hc.trans (mul_le_mul_of_nonneg_right hl (by positivity))
  have hr : ∑ v ∈ V, G.act i (centered U) v ≤
      g*√(((degree b i*U.card:ℕ):ℝ)*V.card) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Nat.cast_mul]
    exact hu.trans (le_of_eq (by ring))
  rw [G.discrepancy] at hr
  exact sub_le_iff_le_add'.mp hr

end UnitaryQFT.Product.Cyclic.Net
