import HexagonV2.Continuous.Minimum
import HexagonV2.Main

/-!
# Optimal size and depth for the continuous alphabet

If the bit precision is at most K times the input width, the same
numbered lists work for arbitrary local gates. We compare their total
gate count with the minimum two-qubit count and their depth with the
minimum number of disjoint layers.
-/

noncomputable section
namespace HexagonV2.Continuous
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Precision (mix mix_apply)
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
  {w n m d a C : ℕ} {e : Pos A ≃ Fin w} {V : Sq A} {ε : ℝ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

variable {D K : ℝ} {v : Numbered w}

/-- One and the same circuit witnesses both upper bounds. The competing
circuits for the two minima may be completely different. -/
structure Bounds (v : Numbered w) (e : Pos A ≃ Fin w) (V : Sq A) (n : ℕ)
    (D ε : ℝ) : Prop where
  accuracy : Meets v.gates e V ε
  continuous : (embed v).Approximates e V ε
  pairs : n ≤ 4*pairMinimum e V ε ∧ pairMinimum e V ε ≤ (embed v).pairs ∧
    (embed v).pairs ≤ (embed v).gates.length
  gates : pairMinimum e V ε ≤ gateMinimum e V ε ∧
    gateMinimum e V ε ≤ (embed v).gates.length ∧ ((embed v).gates.length:ℝ) ≤ D*n
  depth : Real.logb 2 (n:ℝ) ≤ 6*(depthMinimum e V ε:ℝ) ∧
    depthMinimum e V ε ≤ (embed v).layers.length ∧
    ((embed v).layers.length:ℝ) ≤ D*Real.logb 2 (n:ℝ)
  wires : (↑(w + (embed v).auxiliary):ℝ) ≤ D*n

/-- Count all gates of the selected list but only two-qubit gates of
the competitor. Both comparisons use the same error tolerance. -/
theorem Bounds.compare (h : Bounds v e V n D ε) (hD : 0 ≤ D)
    {u : Circuit w} (hu : u.Approximates e V ε) :
    (v.gates.length:ℝ) ≤ 4*D*(u.pairs:ℝ) ∧
    (v.layers.length:ℝ) ≤ 6*D*(u.layers.length:ℝ) := by
  have hp := h.pairs.1.trans (Nat.mul_le_mul_left 4 (least_le hu Circuit.pairs))
  have hd : (depthMinimum e V ε:ℝ) ≤ u.layers.length := by
    exact_mod_cast least_le hu (fun x => x.layers.length)
  rw [← embed_length,← embed_depth]
  constructor
  · have hh : (n:ℝ) ≤ 4*(u.pairs:ℝ) := by exact_mod_cast hp
    exact h.gates.2.2.trans ((mul_le_mul_of_nonneg_left hh hD).trans_eq (by ring))
  · have hh := h.depth.1.trans (mul_le_mul_of_nonneg_left hd (by norm_num))
    exact h.depth.2.2.trans ((mul_le_mul_of_nonneg_left hh hD).trans_eq (by ring))

def factor (C : ℕ) (K : ℝ) := 2*C*((1+K) + Real.logb 2 (1+K))

theorem factor_pos (hc : 0 < C) (hK : 0 ≤ K) : 0 < factor C K := by
  have hl := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (by linarith : 1 ≤ 1+K)
  unfold factor
  positivity

private theorem scale (C : ℕ) (hK : 0 ≤ K) (hn : 4 ≤ n) (hp : 0 < ε) (he : ε < 1)
    (hk : Real.logb 2 (1/ε) ≤ K*n) :
    let x := (n:ℝ) + Real.logb 2 (1/ε)
    2*C*x ≤ factor C K*n ∧
      2*C*Real.logb 2 x ≤ factor C K * Real.logb 2 (n:ℝ) := by
  intro x
  have hb : (1:ℝ) < 2 := by norm_num
  have hB : 1 ≤ 1+K := by linarith
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast show 2 ≤ n by omega
  have hy : 0 ≤ Real.logb 2 (1/ε) :=
    Real.logb_nonneg hb ((le_div_iff₀ hp).mpr (by simpa using he.le))
  have hL : 0 ≤ Real.logb 2 (1+K) := Real.logb_nonneg hb hB
  have hx : 0 < x := by unfold x; positivity
  have hu : x ≤ (1+K)*n := by unfold x; linarith
  have hl := Real.logb_le_logb_of_le hb (by norm_num : (0:ℝ) < 2) hn'
  rw [Real.logb_self_eq_one hb] at hl
  have hu' := Real.logb_le_logb_of_le hb hx hu
  rw [Real.logb_mul (by positivity) (by positivity)] at hu'
  unfold factor
  rw [mul_assoc (2*C:ℝ),mul_assoc (2*C:ℝ)]
  constructor <;> apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (2*C:ℝ))
  · exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · rw [add_mul,add_comm]
    exact hu'.trans (add_le_add (le_mul_of_one_le_right hL hl)
      (le_mul_of_one_le_left (by linarith) hB))

theorem from_discrete (T : Target n V) (hn : 50 ≤ n) (hp : 0 < ε) (he : ε < 1)
    (hK : 0 ≤ K) (hk : Real.logb 2 (1/ε) ≤ K*n)
    (h : SimultaneousBounds v e V n C ε) :
    Bounds v e V n (factor C K) ε := by
  have hv := embed_approximates h.meets
  obtain ⟨hl,hm,hd⟩ := minima T hn he hv
  obtain ⟨⟨_,_,hg⟩,⟨_,_,ht⟩,hw⟩ := h.real (by omega) hp he
  obtain ⟨hu,hz⟩ := scale C hK (by omega) hp he hk
  refine ⟨h.meets,hv,⟨hl,least_le hv Circuit.pairs,(embed v).pairs_le⟩,
    ⟨hm,least_le hv (fun u => u.gates.length),?_⟩,
    ⟨hd,least_le hv (fun u => u.layers.length),?_⟩,hw.trans hu⟩
  · rw [embed_length]
    exact hg.trans hu
  · rw [embed_depth]
    exact ht.trans hz

end HexagonV2.Continuous
