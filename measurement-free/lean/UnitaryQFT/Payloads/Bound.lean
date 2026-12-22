import UnitaryQFT.Payloads.LoadBound
import UnitaryQFT.Payloads.Semantics

/-! The cost of a signed batch is linear in the number of input bits once the counter width is at most a fixed multiple of the word width. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Payloads

open Encoder Arguments

variable {I : Type} [Fintype I] [DecidableEq I] {i : Index I} {r : Reader}
  {α η : ℝ} {a s k n b : ℕ}


variable {m d : ℕ}

theorem bundle_le {i j o h a n k m s g l w : ℕ}
    (hw : 1 ≤ w) (hi : i ≤ w) (hj : j ≤ w) (ho : o ≤ 3*w) (hh : h ≤ w)
    (hr : initialWidth a n k m ≤ 15*w) :
    bundleCost i j o h a n k m s g l ≤ 9*g+l+3000*w*(s+1) := by
  have h₁ := Nat.mul_le_mul_right s hi
  have h₂ := Nat.mul_le_mul_right s hj
  have h₃ := Nat.mul_le_mul_right s hh
  unfold bundleCost signedCost
  rw [Nat.mul_assoc 3000,Nat.mul_add w, Nat.mul_one]
  omega

theorem mask_le (r : Reader) (hn : 0 < n) :
    (maskOrder r n).count ≤ 3*(totalCap r*n) := by
  obtain ⟨_,_,_,_,hu,_,_⟩ := dimension_bound r hn
  simp only [maskOrder,Arguments.tripled,Index.fin,Index.sum,Range]; omega

theorem total_le (r : Reader) (hn : 0 < n) (hk : 1 ≤ k) (h : k ≤ n) (hs : Nat.clog 2 s ≤ n) :
    let w := totalCap r*n
    total r n s k m ≤ (30000000*w*(s+1)+9*changeBudget r n)+
      9*samplingScale r n+phaseFactor r m*n*(s+1) := by
  intro w
  obtain ⟨_,_,hj,he,_,_,hi⟩ := dimension_bound r hn
  have hh : (extraOrder r n).count ≤ w := he
  have h₀ : 1 ≤ w := hn.trans_le hi
  have ha := hs.trans hi
  have ho := mask_le r hn
  obtain ⟨hu,hv⟩ := control_le r hk h hs
  have hl := load_le (l:=sampleBudget r n s k) (s:=s) (b:=changeBudget r n)
    h₀ ha hj ho hh (le_refl w) (n:=panels r n k) (k:=k) (m:=(rowsOf r n).count) hu hv
  refine (bundle_le h₀ hi hj ho hh hv (g:=work r n s k)
    (a:=Nat.clog 2 s) (s:=s) (n:=panels r n k) (k:=k)
    (m:=(rowsOf r n).count) (l:=phaseFactor r m*n*(s+1))).trans ?_
  have hl' : work r n s k ≤ 3100000*w*(s+1)+changeBudget r n+sampleBudget r n s k := hl
  have hx := sample_le r hk h hs
  rw [Nat.mul_assoc 3100000] at hl'
  rw [Nat.mul_assoc 3000,Nat.mul_assoc 30000000]
  omega

def factor (r : Reader) (d m : ℕ) :=
  30000000*totalCap r+9*12000000*totalCap r*(slots r+1)+
    9*200000000*totalCap r*(slots r+d+1)+phaseFactor r m

set_option maxHeartbeats 600000 in
theorem linear (r : Reader) (hn : 0 < n) (hk : 1 ≤ k) (h : k ≤ n) (hs : Nat.clog 2 s ≤ n)
    (hd : countWidth (5*(totalCap r*n)) ≤ d*(s+1)) :
    total r n s k m ≤ factor r d m*n*(s+1) := by
  refine (total_le r hn hk h hs).trans ?_
  have ho := (op_bound r hn).2
  have hp := Nat.mul_le_mul_right (s+1) ho
  have he := Nat.le_mul_of_pos_right (changeBudget r n) (Nat.succ_pos s)
  have hu : slots r+countWidth (5*(totalCap r*n))+1 ≤ (slots r+d+1)*(s+1) := by
    ring_nf at hd ⊢; omega
  have hv := Nat.mul_le_mul_left (200000000*(totalCap r*n)) hu
  dsimp only [samplingScale,factor]
  linear_combination 9 * (he.trans hp) + 9 * hv

end Payloads

end UnitaryQFT.Preprocessing.Wired
