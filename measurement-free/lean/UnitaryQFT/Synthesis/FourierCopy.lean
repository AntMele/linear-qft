import UnitaryQFT.Synthesis.Readout

/-! Appendix I. A single shear on the computational basis copies an
entire array of linear combinations of Fourier labels. Its matrix is
the transpose of the one acting on the labels. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT LinearQFT.Circuit Finset Matrix Encoding Twirl Subword Dyadic Shifts

variable {q k w : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def subtract (G : Matrix I (Fin k) ℤ) (z : Words q k × (I → Word q)) :=
  (z.1 - applyWords Gᵀ z.2, z.2)

def spread (G : Matrix I (Fin k) ℤ) (q : ℕ) :=
  move (subtract (q := q) G) *
    onRight (Words q k) (parallel (fun _ : I => wordHadamards q))

def frequencies (G : Matrix I (Fin k) ℤ) (t : Words q k) : Ket (I → Word q) :=
  fun y => parallel (fun _ : I => qft q) y (applyWords G t)

omit [DecidableEq I] in
theorem duality (G : Matrix I (Fin k) ℤ) (t : Words q k) (y : I → Word q) :
    ∑ i, t i * applyWords Gᵀ y i = ∑ j, applyWords G t j * y j := by
  simp only [applyWords, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

omit [DecidableEq I] in
theorem transfer (G : Matrix I (Fin k) ℤ) (t x : Words q k) (y : I → Word q) :
    copies k (qft q) (x + applyWords Gᵀ y) t * (∏ _ : I, sc q) =
      copies k (qft q) x t * frequencies G t y := by
  simp only [frequencies,copies,parallel,of_apply,qft_apply,Pi.add_apply,
    mul_add,prod_mul_distrib,← χ_sum,Finset.sum_add_distrib,χ_add,duality]
  ring

theorem spread_keeps (G : Matrix I (Fin k) ℤ) (q : ℕ) :
    Keeps (copies k (qft q)) (spread G q) (frequencies G) := by
  intro x y t
  have hc (z : Word q) : wordHadamards q z 0 = sc q := by
    have h := wordHadamards_apply q
    rw [mul_basis] at h
    exact congrFun h z
  have entry (u : Words q k) :
      spread G q (x,y) (u,zeros (I → Word q)) =
        if x + applyWords Gᵀ y = u then ∏ _ : I, sc q else 0 := by
    rw [spread,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
    simp only [move,of_apply,subtract,Prod.mk.injEq,eq_sub_iff_add_eq,
      ite_mul,one_mul,zero_mul,ite_and,onRight_apply,Finset.sum_ite_eq,mem_univ,
      if_true,parallel,zeros_array,zeros_word,hc]
  simp only [entry,ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,if_true]
  rw [mul_comm, transfer]

variable {A B : Type} [Fintype A] [DecidableEq A] [Reg B] [Fintype B]

theorem keeps_after {F : Sq A} {U : Sq (A × B)} {v : A → Ket B}
    (hu : Keeps F U v) (W : Sq B) :
    Keeps F (onRight A W * U) (fun t b => ∑ z, W b z * v t z) := by
  intro x b t
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,onRight_apply,ite_mul,
    zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,mem_univ,if_true,Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [mul_assoc]
  rw [← Finset.mul_sum, hu]
  ring

def amplitudes (G : Matrix I (Fin k) ℤ) (w : ℕ) (t : Words q k) : Ket (I → Word q) :=
  fun y => parallel (fun _ : I => (truncated q w)ᴴ * qft q) y (applyWords G t)

def estimate (G : Matrix I (Fin k) ℤ) (q w : ℕ) :=
  onRight (Words q k) (parallel (fun _ : I => (truncated q w)ᴴ)) * spread G q

theorem estimate_keeps (G : Matrix I (Fin k) ℤ) (q w : ℕ) :
    Keeps (copies k (qft q)) (estimate G q w) (amplitudes G w) := by
  have h := keeps_after (spread_keeps G q) (parallel (fun _ : I => (truncated q w)ᴴ))
  have he : amplitudes G (q := q) w =
      fun t y => ∑ z, parallel (fun _ : I => (truncated q w)ᴴ) y z * frequencies G t z := by
    funext t y
    rw [amplitudes,← parallel_mul,Matrix.mul_apply]
    rfl
  rw [he]
  exact h

end UnitaryQFT.Readout
