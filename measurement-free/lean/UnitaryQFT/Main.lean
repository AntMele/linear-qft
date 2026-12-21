import UnitaryQFT.Circuit.Amplify
import UnitaryQFT.Circuit.Controlled
import UnitaryQFT.Bounds.Lower

/-! The boundary of the gate-level reduction. Layers describes the two
tasks still needed before the final calibration. Neither of its error
conditions mentions the target QFT matrix. -/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit
open scoped Matrix.Norms.L2Operator

/-- K bounds the precision overhead. G bounds the resource overhead.
A is the prescribed-overlap block, and S implements the corrected average.
The width q, number of words r, and path matrix A are witnesses. -/
def Layers (K G : ℕ) : Prop :=
  ∀ P l : ℕ, (∃ h : ℕ, P = 2^h) → K * (l+1) ≤ P →
    ∃ (q r w : ℕ) (A : Sq (Word P)) (S : Sq (Word P × Word w)) (e : P = q*r),
      q/2 + q/2 = q ∧ w ≤ G*P ∧ Gates 3 S (G*P) (G*P) ∧
      let Φ : Angle P := fun i j => near q r (castWord e i) (castWord e j)
      let R : Angle P := fun i j => residual q r (castWord e i) (castWord e j)
      ‖((retainedMatrix Φ)ᴴ * A).trace / (2:ℂ)^P - targetOverlap‖ ≤ 1 / 2^l ∧
      ‖zeroBlock (init (Word P) 0) S - (7/8:ℂ) • shiftAverage Φ R A‖ ≤ 1 / 2^l

variable {P K G k : ℕ}

theorem scaled_transform (h : Layers K G) (hp : ∃ h : ℕ, P = 2^h)
    (hl : K * (k+2) ≤ P) :
    ∃ (w : ℕ) (S : Sq (Word P × Word w)), w ≤ G*P ∧ Gates 3 S (G*P) (G*P) ∧
      ‖zeroBlock (init (Word P) 0) S - targetScale • qft P‖ ≤ 1 / 2^k := by
  obtain ⟨q,r,w,A,S,e,even,hw,hS,ho,hc⟩ := h P (k+1) hp hl
  subst P
  refine ⟨w,S,hw,hS,?_⟩
  have hh := overlap_error (A := A) (J := init (Word (q*r)) (0 : Word w))
    (S := S) (δ := 1/2^(k+1)) (ε := 1/2^(k+1)) (split_words q r even) hc ho
  refine hh.trans ?_
  rw [pow_succ]
  field_simp
  norm_num

def calibratedFactor (G : ℕ) := 400*G + 1300

/-- The gate-level reduction consumes two forward calls and one inverse.
The comparison, all reflections and the global sign have explicit costs. -/
theorem short_of_layers (h : Layers K G) (hk : 0 < K) :
    Short (8*K) (calibratedFactor G) := by
  intro P k hp hsize
  let m := 2*k+6
  have hl : K*(m+2) ≤ P := by
    refine le_trans ?_ hsize
    unfold m
    nlinarith
  have hm : m+2 ≤ P := (Nat.le_mul_of_pos_left _ hk).trans hl
  obtain ⟨w,U,hw,hU,hu⟩ := scaled_transform h hp hl
  obtain ⟨V,hV,hv⟩ := rescale hU factor_small m
  have he := (amplify_bound (init_iso (0 : Word (w+m))) hV.iso (qft_iso P)).trans
    (mul_le_mul_of_nonneg_left (half_error hu hv) (by norm_num))
  have hs : 20 * (3/(2:ℝ)^m) ≤ (1/2^k)^2 := by
    unfold m
    rw [pow_add, mul_comm 2 k, pow_mul]
    field_simp
    norm_num
  have hc := amplification_cost hV
  refine ⟨w+m,?_,_,routed (hc.mono ?_ ?_),
    (operator_error_iff _ _ (by positivity)).mpr (le_of_sq_le_sq (he.trans hs) (by positivity))⟩
  all_goals
    have : max (m+3) (G*P) ≤ m+3+G*P := by omega
    unfold calibratedFactor
    linarith

theorem upper_of_layers {n : ℕ} {ε : ℝ} (h : Layers K G) (hk : 0 < K)
    (hn : 0 < n) (hε : 0 < ε) :
    Target n (precision ε) (8*K) (calibratedFactor G) ε ∧
    ControlledTarget n (precision ε) (8*K) (calibratedFactor G) ε := by
  have ht := arbitrary_accuracy (short_of_layers h hk) (by omega) hn hε
  exact ⟨ht,control_target ht⟩

end UnitaryQFT
