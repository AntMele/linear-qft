import UnitaryQFT.Payloads.Bound

/-! For the subword width chosen in the paper the sampler counters fit in a constant number of words. The printed batch has linear size and the same mean as the classical table. -/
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


open Calibration

variable {C j p : ℕ}

def allowance (r : Reader) (C : ℕ) :=
  5*totalCap r + 2*divisor (Preprocessing.Seed.exponent C)

theorem fits (r : Reader) (hn : n ≤ 2^p)
    (hp : 2*divisor (Preprocessing.Seed.exponent C) ≤ p+1) :
    countWidth (5*(totalCap r*n)) ≤ allowance r C*(side C p+1) := by
  let k := 5*totalCap r
  have hw : countWidth (5*(totalCap r*n)) ≤ k+p := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add,←mul_assoc]
    exact Nat.succ_le_of_lt ((Nat.mul_le_mul_left k hn).trans_lt
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n:=k)) (by positivity)))
  have hb : p+1 < 2*divisor (Preprocessing.Seed.exponent C)*side C p := (subword_bounds hp).2.2
  refine hw.trans ?_
  unfold allowance k
  rw [add_mul,mul_add,mul_one,mul_add (2*_),mul_one]; omega

variable {c : Choice r α η} (hm : Nonempty (Matrices r i α η))
    (h : Ready c i (side C p)) {T : Lists (side C p)} {w : Recenter.Output (side C p)}

def costFactor (r : Reader) (C j : ℕ) := factor r (allowance r C) (localFactor C j)

def calibratedBatch (j : ℕ) (T : Lists (side C p)) :=
  runBatch hm h (localList (side C p) j T.product)

theorem batch_aux {u : Circuit (Shift (side C p))} {L : Calibration.Local (side C p)}
    (hu : Has u (Calibration.matrix L.amplitude)) (hx : ∀ y, L.amplitude 0 y = 1) :
    Has (runBatch hm h u) (target (Classical.choice hm) h (response L)) := by
  change Has u (diagonal (response L)) at hu
  exact pipeline_has (u:=u) (f:=response L) (Classical.choice hm) h hu hx

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1700000 in
theorem certified (ht : T.Valid C) (hv : Recenter.Verified C j p T w)
    (hp : 2*divisor (Preprocessing.Seed.exponent C) ≤ p+1)
    (hi : i.count ≤ 2^p) (hsize : (totalCap r:ℝ) ≤ (2*Dyadic.wordWidth p:ℕ)*density c.group) :
    let U := calibratedBatch hm h j T
    Size U (costFactor r C j*i.count*(side C p+1)) ∧
    ∃ B, Has U B ∧
      ‖B - ((3/4:ℂ)*w.localPhase.mean ^ exponent r i.count) •
        diagonal (ideal : Input I (side C p) → ℂ)‖ ≤ 1/2^(2*Dyadic.wordWidth p*(limit c.group i.count+1)) := by
  intro U
  let M := Classical.choice hm
  obtain ⟨hg,hu,_⟩ := match_table ht hv
  have he := local_valid hv
  have hs : 1 ≤ side C p := h.word
  have h₁ := h.large
  have h₂ : c.group ≤ i.count :=
    (Nat.le_mul_of_pos_right _ (show 0 < 3*(Nat.clog 2 (side C p)+1) by omega)).trans h₁
  have h₃ : Nat.clog 2 (side C p) ≤ i.count := le_trans
    (by omega : Nat.clog 2 (side C p) ≤ 3*(Nat.clog 2 (side C p)+1))
    ((Nat.le_mul_of_pos_left _ c.positive).trans h₁)
  have hk : side C p ≤ Dyadic.wordWidth p :=
    Nat.le_of_dvd (by unfold Dyadic.wordWidth; positivity) (subword_packing hp).2.1
  refine ⟨(pipeline_size M h (hg.mono (Nat.mul_le_mul_left _ (Nat.le_succ _)))).mono
    (linear r h.nonempty c.positive h₂ h₃ (fits r hi hp)),target M h (response w.localPhase),?_,?_⟩
  · exact batch_aux (L:=w.localPhase) (u:=localList (side C p) j T.product) hm h hu
      (fun y => (he.axis y).2)
  · exact target_bound M h he (by omega) hsize (by omega)

end Payloads

end UnitaryQFT.Preprocessing.Wired
