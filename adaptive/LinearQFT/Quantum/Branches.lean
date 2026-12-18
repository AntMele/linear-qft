import LinearQFT.Quantum.Registers

/-!
Branchwise exact implementation. An unnormalized Kraus operator can differ
from a target by a scalar. Its squared modulus is the branch probability.
-/

noncomputable section
namespace LinearQFT
open Matrix Finset
open scoped ComplexConjugate

variable {A B C D : Type}

theorem scalar_evolve [Fintype A] (c : ℂ) (U : Op A B) (X : Sq A) :
    (c • U) * X * (c • U)ᴴ = (↑(‖c‖^2) : ℂ) • (U * X * Uᴴ) := by
  rw [Matrix.smul_mul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, Complex.mul_conj, Complex.sq_norm]

namespace Process

def coords (F : Process A B) (out : D ≃ B) (inp : C ≃ A) : Process C D :=
  ⟨F.Outcome, fun i => (F.K i).submatrix out inp⟩

def afterLeft (A : Type) [DecidableEq A] (F : Process B C) : Process (A × B) (A × C) :=
  ⟨F.Outcome, fun i => onRight A (F.K i)⟩

/-- All outcomes implement the same linear map, up to a scalar. -/
def Exact (F : Process A B) (U : Op A B) : Prop :=
  ∃ c : F.Outcome → ℂ, (∀ i, F.K i = c i • U) ∧ ∑ i, ‖c i‖ ^ 2 = 1

variable {F : Process A B} {U : Op A B}

theorem Exact.single (U : Op A B) : (Process.single U).Exact U := by
  refine ⟨fun _ => 1, fun _ => ?_, ?_⟩
  · rw [one_smul]; rfl
  · change (∑ _ : Unit, ‖(1:ℂ)‖^2) = 1
    simp

theorem Exact.coords (h : F.Exact U) (out : D ≃ B) (inp : C ≃ A) :
    (F.coords out inp).Exact (U.submatrix out inp) := by
  obtain ⟨c,hc,hw⟩ := h
  refine ⟨c, fun i => ?_, hw⟩
  change (F.K i).submatrix out inp = _
  rw [hc]
  rfl

theorem Exact.withRef (h : F.Exact U) (R : Type) [DecidableEq R] :
    (F.withRef R).Exact (onLeft U R) := by
  obtain ⟨c,hc,hw⟩ := h
  refine ⟨c, fun i => ?_, hw⟩
  change onLeft (F.K i) R = _
  rw [hc]
  ext ⟨j,r⟩ ⟨k,s⟩
  by_cases hh : r = s <;> simp [onLeft_apply, hh]

theorem Exact.afterLeft (h : F.Exact U) (R : Type) [DecidableEq R] :
    (F.afterLeft R).Exact (onRight R U) :=
  (h.withRef R).coords (Equiv.prodComm _ _) (Equiv.prodComm _ _)

theorem Exact.seq [Fintype B] {G : Process B C} {V : Op B C}
    (h : F.Exact U) (g : G.Exact V) : (F.seq G).Exact (V * U) := by
  obtain ⟨c,hc,hw⟩ := h
  obtain ⟨d,hd,hv⟩ := g
  refine ⟨fun i => d i.2 * c i.1, ?_, ?_⟩
  · rintro ⟨i,j⟩
    change G.K j * F.K i = (d j * c i) • (V * U)
    rw [hd, hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · change ∑ i : Σ _ : F.Outcome, G.Outcome, ‖d i.2 * c i.1‖^2 = 1
    simp only [Fintype.sum_sigma, norm_mul, mul_pow, ← sum_mul, hv, one_mul, hw]

theorem Exact.act [Fintype A] (h : F.Exact U) (X : Sq A) : F.act X = U * X * Uᴴ := by
  obtain ⟨c,hc,hw⟩ := h
  simp only [Process.act, hc, scalar_evolve, ← sum_smul, ← Complex.ofReal_sum, hw,
    Complex.ofReal_one, one_smul]

variable [Fintype A] [Fintype B]

theorem Exact.tp (h : F.Exact U) (hu : IsIso U) : F.TP := by
  obtain ⟨c,hc,hw⟩ := h
  intro x
  simp only [hc, smul_mulVec, len_smul, mul_pow, hu x, ← sum_mul, hw, one_mul]

theorem Exact.diamond (h : F.Exact U) : DiamondLE F (Process.single U) 0 :=
  DiamondLE.of_eq fun X => by rw [h.act, single_act]

theorem TP.coords [Fintype C] [Fintype D] (h : F.TP) (out : D ≃ B) (inp : C ≃ A) :
    (F.coords out inp).TP := by
  intro x
  change (∑ i, len ((F.K i).submatrix out inp *ᵥ x) ^ 2) = _
  simp only [submatrix_mulVec_equiv, Function.comp_def, len_reindex]
  simpa only [Function.comp_def, len_reindex] using h (x ∘ inp.symm)

theorem TP.afterLeft (h : F.TP) (R : Type) [Fintype R] [DecidableEq R] :
    (F.afterLeft R).TP :=
  (h.withRef R).coords (Equiv.prodComm _ _) (Equiv.prodComm _ _)

end Process
end LinearQFT
