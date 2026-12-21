import UnitaryQFT.Product.LiftSpectrum

/-! Appendix H. A regular bipartite graph is given by one permutation
per matching. Its only spectral assumption concerns real vectors with
zero mean. We derive both the edge bound needed for sampling and the
complex estimate at the trivial character. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Base
open Finset
open scoped Classical Real

variable {I : Type} [Fintype I] {h : ℕ} (σ : Fin h → Equiv.Perm I)

def Good : Prop :=
  ∀ x : I → ℝ, ∑ u, x u = 0 →
    ∑ v, (∑ j, x (σ j v))^2 ≤ 9 * (h:ℝ) * ∑ u, (x u)^2

def ExistsAt (h n : ℕ) := ∃ σ : Fin h → Equiv.Perm (Fin n), Good σ

/-- Edges are indexed by their receiver and matching, so parallel
edges are counted with multiplicity and may carry independent shifts. -/
def edges (U V : Finset I) : Finset (I × Fin h) :=
  univ.filter (fun z => z.1 ∈ V ∧ σ z.2 z.1 ∈ U)

theorem sum_edges {K : Type} [AddCommMonoid K] (U V : Finset I) (f : I × Fin h → K) :
    ∑ z ∈ edges σ U V, f z = ∑ v ∈ V, ∑ j, if σ j v ∈ U then f (v,j) else 0 := by
  rw [edges,sum_filter,Fintype.sum_prod_type,← univ_inter V,← filter_mem_eq_inter,sum_filter]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ V <;> simp [hv]

theorem discrepancy (U V : Finset I) :
    ∑ v ∈ V, ∑ j, Net.centered U (σ j v) =
      ((edges σ U V).card:ℝ) - h * (U.card:ℝ) * V.card / Fintype.card I := by
  have he := sum_edges σ U V (fun _ => (1:ℝ))
  rw [sum_const,nsmul_eq_mul,mul_one] at he
  simp only [Net.centered,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,he]
  ring

theorem Good.edges_bound [Nonempty I] (hg : Good σ) (U V : Finset I) :
    let a := √((h:ℝ) * U.card * V.card)
    ((edges σ U V).card:ℝ) * Fintype.card I ≤ a^2 + 3*a*Fintype.card I := by
  let f := fun v => ∑ j, Net.centered U (σ j v)
  have he := (hg _ (Net.centered_sum U)).trans
    (mul_le_mul_of_nonneg_left (Net.centered_energy U) (by positivity))
  have hs : ∑ v ∈ V, (f v)^2 ≤ _ := (sum_le_sum_of_subset_of_nonneg
    (subset_univ V) (fun i _ _ => sq_nonneg (f i))).trans he
  have hc := sum_mul_sq_le_sq_mul_sq V f (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul] at hc
  have hu : ∑ v ∈ V, f v ≤ 3 * √((h:ℝ)*U.card*V.card) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact hc.trans ((mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by ring))
  unfold f at hu
  rw [discrepancy] at hu
  dsimp
  rw [Real.sq_sqrt (by positivity)]
  have hn : (0:ℝ) < Fintype.card I := by positivity
  have hh := (le_div_iff₀ hn).mp (sub_le_comm.mp hu)
  linarith

theorem Good.complex (hg : Good σ) (x : I → ℂ) (hx : ∑ u, x u = 0) :
    ∑ v, ‖∑ j, x (σ j v)‖^2 ≤ 9 * (h:ℝ) * ∑ u, ‖x u‖^2 := by
  have hr := hg (fun i => (x i).re) (by rw [← Complex.re_sum,hx]; rfl)
  have hi := hg (fun i => (x i).im) (by rw [← Complex.im_sum,hx]; rfl)
  have hh (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring
  simp only [hh,Complex.re_sum,Complex.im_sum,sum_add_distrib,mul_add]
  exact add_le_add hr hi

end UnitaryQFT.Product.Cyclic.Base
