import LinearQFT.Quantum.Attach

/-!
Ensemble descriptions of a density matrix can be changed independently at
each index. This is how the twirl is used without supplying hidden errors
to the classical controller.
-/

noncomputable section
namespace LinearQFT
open Matrix Finset

variable {A I J T : Type}

def Law.uniform (A : Type) [Fintype A] [Nonempty A] : Law A where
  mass _ := (Fintype.card A : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)

section
variable [Fintype I]

def ensemble (P : Law I) (v : I → Ket A) := average P (fun i => pureState (v i))

theorem ensemble_entry (P : Law I) (v : I → Ket A) (a b : A) :
    ensemble P v a b = ∑ i, (P.mass i:ℂ) * (v i a * star (v i b)) := by
  simp only [ensemble, avg_entry, pureState, vecMulVec_apply, Pi.star_apply]

theorem ensemble_tensor {B : Type} [Fintype J] (P : Law I) (v : I → Ket A)
    (Q : Law J) (w : J → Ket B) :
    ensemble (P.product Q) (fun i => pairKet (v i.1) (w i.2)) =
      tensor (ensemble P v) (ensemble Q w) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rw [tensor_entry, ensemble_entry, ensemble_entry, ensemble_entry, Fintype.sum_prod_type,
    sum_mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [Law.product, pairKet, StarMul.star_mul, Complex.ofReal_mul]
  ring

variable [Fintype T] [DecidableEq T]

theorem ensemble_iid (P : Law I) (v : I → Ket A) :
    ensemble (P.iid T) (fun x => bundle (fun i => v (x i))) =
      parallel (fun _ : T => ensemble P v) := by
  ext a b
  simp only [ensemble_entry, parallel, of_apply, bundle, Law.iid,
    Complex.ofReal_prod, Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x =>
    (P.mass x : ℂ) * (v x (a i) * star (v x (b i))))).symm

theorem iid_congr [Fintype J] {P : Law I} {Q : Law J} {v : I → Ket A} {w : J → Ket A}
    (h : ensemble P v = ensemble Q w) :
    ensemble (P.iid T) (fun x => bundle (fun i => v (x i))) =
      ensemble (Q.iid T) (fun x => bundle (fun i => w (x i))) := by
  rw [ensemble_iid, ensemble_iid, h]

end

end LinearQFT
