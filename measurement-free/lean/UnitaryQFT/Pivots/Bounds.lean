import UnitaryQFT.Pivots.Sampling

/-! The counters use logarithmically many bits. The repetition factor is fixed before the input length is known. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse
set_option synthInstance.maxSize 8192

namespace Pivots

open Encoder Arguments

variable {I : Type} [Fintype I] [DecidableEq I] {i : Index I} {r : Reader}
  {α η : ℝ} {a s k n b : ℕ}


def controls (r : Reader) (n s k : ℕ) :=
  2+(Nat.clog 2 s+(panels r n k*(1+k)+(rowsOf r n).count))

def selectedBits (r : Reader) (n s k : ℕ) := 2+(Nat.clog 2 s+panels r n k*k)

theorem panel_le (r : Reader) {n k : ℕ} (hk : 1 ≤ k) (h : k ≤ n) :
    panels r n k ≤ panels r n k*k ∧ panels r n k*k ≤ 5*(totalCap r*n) := by
  obtain ⟨_,_,hj,he,_,_,hn⟩ := dimension_bound r (n:=n) (by omega)
  have he' : (extraOrder r n).count ≤ totalCap r*n := he
  refine ⟨Nat.le_mul_of_pos_right _ hk,(Nat.div_mul_le_self _ _).trans ?_⟩
  unfold cells
  rw [Code.cellSize]
  omega

theorem control_le (r : Reader) {n s k : ℕ} (hk : 1 ≤ k) (h : k ≤ n) (hs : s ≤ n) :
    selectedBits r n s k ≤ controls r n s k ∧ controls r n s k ≤ 15*(totalCap r*n) := by
  have hh := panel_le r hk h
  have := index_le s
  have hd := dimension_bound r (n:=n) (by omega)
  unfold selectedBits controls
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem count_le {u v : ℕ} (h : u ≤ v) : countWidth u ≤ countWidth v :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (Nat.succ_le_of_lt (h.trans_lt (width_count v).2.1))

theorem op_bound (r : Reader) {n : ℕ} (h : 0 < n) :
    let w := totalCap r*n
    rowBudget r n ≤ 12000000*w*(slots r+1) ∧
    changeBudget r n ≤ 12000000*w*(slots r+1) := by
  intro w
  obtain ⟨ha,_,hj,_,hu,hc,hn⟩ := dimension_bound r h
  have hv : (maskOrder r n).count ≤ 3*w := by
    simp only [maskOrder,Arguments.tripled,Index.fin,Index.sum,Range,w]; omega
  have hm := Nat.mul_le_mul_right (slots r) hv
  have hl := Nat.mul_le_mul_right (slots r) hj
  have hg : eligibleBudget r n ≤ 8000000*w := by
    unfold eligibleBudget rawEdges w
    omega
  have hu' : rawEdges r n ≤ 56*w := by unfold rawEdges w;omega
  unfold rowBudget changeBudget
  unfold w at *
  ring_nf at hm hl ⊢
  omega

def samplingScale (r : Reader) (n : ℕ) :=
  let w := totalCap r*n
  200000000*w*(slots r+countWidth (5*w)+1)

set_option maxHeartbeats 600000 in
theorem sample_le (r : Reader) {n s k : ℕ} (hk : 1 ≤ k) (h : k ≤ n) (hs : s ≤ n) :
    sampleBudget r n s k ≤ samplingScale r n := by
  let w := totalCap r*n
  obtain ⟨_,_,hj,_,_,_,hn⟩ := dimension_bound r (n:=n) (by omega)
  obtain ⟨hu,hv⟩ := panel_le r hk h
  have := index_le s
  have he : panels r n k*k + panels r n k + k + Nat.clog 2 s + (rowsOf r n).count + 1 ≤ 14*w := by
    unfold w; omega
  have hb : countWidth (panels r n k*k) + countWidth (rowsOf r n).count + 1 ≤
      2*countWidth (5*w)+1 := by
    have := count_le hv
    have := count_le (show (rowsOf r n).count ≤ 5*w by unfold w; omega)
    unfold w at *; omega
  have ho := (op_bound r (n:=n) (by omega)).1
  unfold sampleBudget Code.samplerCost
  refine (Nat.add_le_add (Nat.mul_le_mul_left 2 ho) (Nat.mul_le_mul
    (Nat.mul_le_mul_left 3000000 he) hb)).trans ?_
  change 2*(12000000*w*(slots r+1)) + 3000000*(14*w)*(2*countWidth (5*w)+1) ≤
    200000000*w*(slots r+countWidth (5*w)+1)
  generalize slots r = a
  generalize countWidth (5*w) = b
  ring_nf
  omega

end Pivots

end UnitaryQFT.Preprocessing.Wired
