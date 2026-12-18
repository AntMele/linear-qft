import LinearQFT.Quantum.Composition

/-!
Measurement statistics for a general finite instrument. The measured
registers may themselves be quantum systems. We keep only the classical
outcome when computing total variation distance.
-/

noncomputable section
namespace LinearQFT.Process
open Matrix Finset

variable {A B : Type} [Fintype A] [Fintype B] {F : Process A B}

def probability (F : Process A B) (X : Sq A) (i : F.Outcome) :=
  (F.K i * X * (F.K i)ᴴ).trace.re

def variation (F : Process A B) (X Y : Sq A) :=
  (∑ i, |F.probability X i - F.probability Y i|) / 2

def signed (F : Process A B) (z : F.Outcome → ℂ) : Sq A :=
  ∑ i, z i • ((F.K i)ᴴ * F.K i)

theorem signed_contraction (h : F.TP) (z : F.Outcome → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    OpLE (F.signed z) 1 := by
  apply opLE_of_pair _ zero_le_one
  intro x y
  simp only [signed,sum_mulVec,dotProduct_sum, Matrix.smul_mulVec,
    ← mulVec_mulVec,dotProduct_smul,smul_eq_mul,one_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, len (F.K i *ᵥ x)*len (F.K i *ᵥ y) := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul,hz,one_mul,dotProduct_mulVec,← star_mulVec]
      exact cauchy _ _
    _ ≤ _ := by
      simpa only [h x,h y,Real.sqrt_sq (len_nonneg _)] using
        Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => len (F.K i *ᵥ x))
          (fun i => len (F.K i *ᵥ y))

theorem signed_value (F : Process A B) (z : F.Outcome → ℂ) (X : Sq A) :
    (F.signed z * X).trace = ∑ i, z i * (F.K i * X * (F.K i)ᴴ).trace := by
  simp only [signed,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm]

theorem variation_le (h : F.TP) {X Y : Sq A} {δ : ℝ} (hd : TraceLE (X-Y) δ) :
    F.variation X Y ≤ δ/2 := by
  let z (i : F.Outcome) : ℂ := if F.probability X i < F.probability Y i then -1 else 1
  have hz (i : F.Outcome) : ‖z i‖ = 1 := by unfold z; split <;> simp
  have hu := hd _ (signed_contraction h z hz)
  have he : (F.signed z * (X-Y)).trace.re =
      ∑ i, |F.probability X i - F.probability Y i| := by
    rw [Matrix.mul_sub,trace_sub,signed_value,signed_value,← sum_sub_distrib,Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold z
    split
    · next hs =>
      rw [abs_of_neg (sub_neg.mpr hs)]
      simp [probability]; ring
    · next hs =>
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hs))]
      simp [probability]
  unfold variation
  rw [← he]
  exact div_le_div_of_nonneg_right ((Complex.re_le_norm _).trans hu) (by norm_num)

end LinearQFT.Process
