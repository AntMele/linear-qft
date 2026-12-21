import UnitaryQFT.Main
import UnitaryQFT.Quantum.Ideal
import UnitaryQFT.Inverse.Normalize

/-!
# Reduction to finite-gate synthesis

The ideal matrix here is the two comparison layers with two factors of
63/64 and the truncated inverse series for the third factor. We still
need the finite circuit implementing this block and the coherent weighted
sum with the required cost. There is no assumed instance of Synthesis.
-/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit
open scoped Matrix.Norms.L2Operator

variable {q k p j K G : ℕ}

def normalized (q k j : ℕ) : Sq (Register q k) :=
  ((63/64 : ℂ)^2 * Inverse.normalizer q k j) • comparisonBlock q k

theorem normalized_overlap (even : q/2 + q/2 = q)
    (hp : q*(2*(k+1)) = 2^p) (large : 64 ≤ q*(2*(k+1)))
    (width : 256 * Nat.clog 2 (2*(q*(2*(k+1)))) ≤ q)
    (cutoff : q*(2*(k+1)) ≤ p*j) :
    ‖((retainedMatrix (near q (2*(k+1))))ᴴ * normalized q k j).trace /
      (2:ℂ)^(q*(2*(k+1))) - targetOverlap‖ ≤ 1 / 2^(q*(2*(k+1))) := by
  have hq : 0 < q := Nat.pos_of_mul_pos_right (by omega : 0 < q*(2*(k+1)))
  have ht := (Inverse.normalize_overlap even hp large (Nat.le_mul_of_pos_right _ (by omega))
    width (show k ≤ q*(2*(k+1)) from le_trans (by omega : k ≤ 2*(k+1))
      (Nat.le_mul_of_pos_left _ hq)) cutoff (finalWords q k) (finalWords_gram q k)).2
  rw [comparison_overlap _ _ _ (finalWords_gram q k)] at ht
  rw [normalized, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_div_assoc, (word_overlap q k even).1,
    mul_assoc, targetOverlap, pow_succ _ 2, ← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ht

/-- U describes the ideal batches. S must implement their corrected average
over the finite gate set and include all costs, including workspace. -/
def Realization (q k j G l : ℕ) : Prop :=
  let P := q*(2*(k+1))
  ∃ (u w : ℕ) (U : Sq (Word P × Word u)) (S : Sq (Word P × Word w)),
    IsIso U ∧ w ≤ G*P ∧ Gates 3 S (G*P) (G*P) ∧
    ‖zeroBlock (init (Word P) 0) U - normalized q k j‖ ≤ 1 / 2^l ∧
    ‖zeroBlock (init (Word P) 0) S - Taylor.averaged q (2*(k+1)) U 0‖ ≤ 1 / 2^l

def Synthesis (K G : ℕ) : Prop :=
  ∀ p l : ℕ, K*(l+1) ≤ 2^p →
    ∃ q k j : ℕ, q*(2*(k+1)) = 2^p ∧ q/2 + q/2 = q ∧
      256 * Nat.clog 2 (2*(2^p)) ≤ q ∧ 2^p ≤ p*j ∧ Realization q k j G l

private theorem combine_precision {P l : ℕ} (h : l+1 ≤ P) :
    1 / (2:ℝ)^(l+1) + 1 / 2^P ≤ 1 / 2^l := by
  have ha : 1 / (2:ℝ)^P ≤ 1 / 2^(l+1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  refine (add_le_add le_rfl ha).trans ?_
  rw [pow_succ]
  field_simp
  norm_num

theorem layers_of_synthesis (h : Synthesis K G) (hk : 0 < K) : Layers (2*K+64) G := by
  rintro _ l ⟨p,rfl⟩ hl
  have hs : K*(l+1+1) ≤ 2^p := by nlinarith
  have hl' : l+1 ≤ 2^p := by nlinarith
  have large : 64 ≤ 2^p := by nlinarith
  obtain ⟨q,k,j,hp,even,width,cutoff,u,w,U,S,hu,hw,hS,hU,hs'⟩ := h p (l+1) hs
  rw [← hp] at large hl' width cutoff ⊢
  let A := zeroBlock (init (Register q k) (0 : Word u)) U
  refine ⟨q,2*(k+1),w,A,S,rfl,even,hw,hS,?_,?_⟩
  · have htr := trace_stability (retained_iso q k) ((operator_error_iff _ _ (by positivity)).mpr hU)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add htr (normalized_overlap even hp large width cutoff)).trans (combine_precision hl'))
  · have he := Taylor.averaged_error even (by omega) width hu 0
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add hs' he).trans (combine_precision hl'))

/-- The finite gate upper bounds are conditional on Synthesis. -/
theorem paper_reduction {n : ℕ} {ε : ℝ} (h : Synthesis K G) (hk : 0 < K)
    (hn : 0 < n) (hε : 0 < ε) :
    Target n (precision ε) (8*(2*K+64)) (calibratedFactor G) ε ∧
    ControlledTarget n (precision ε) (8*(2*K+64)) (calibratedFactor G) ε :=
  upper_of_layers (layers_of_synthesis h hk) (by omega) hn hε

end UnitaryQFT
