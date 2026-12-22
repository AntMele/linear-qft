import HexagonV2.Boost.Transport

/-!
# Counting gates, work qubits and depth on the same scale

At a batch of K words the two scales are Kq and q. Bounding the
logarithm of the first by twice the second also covers the counters
and the tests on long registers.
-/

noncomputable section
namespace HexagonV2.Boost
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Shifts
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Twice HexagonV2.Correction
open scoped ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] {m p a c k g d n q : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


structure Limits (n q : ℕ) : Prop where
  size : 0 < n
  layers : 0 < q
  upper : n ≤ 2^(2*q)

theorem Limits.batch (hk : 0 < k) (hq : 0 < q) (h : k ≤ 2^q) : Limits (k*q) q :=
  ⟨Nat.mul_pos hk hq,hq,by rw [two_mul,pow_add]; exact Nat.mul_le_mul h Nat.lt_two_pow_self.le⟩

theorem Limits.clog (hn : Limits n q) (h : m ≤ c*n) : Nat.clog 2 m + 1 ≤ (c+3)*q := by
  have hh : Nat.clog 2 m ≤ c + 2*q := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    exact h.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le hn.upper)
  have := Nat.le_mul_of_pos_right c hn.layers
  rw [add_mul]
  have := hn.layers
  omega

theorem Limits.incr (hn : Limits n q) (h : m ≤ c*n) : m+1 ≤ (c+1)*n := by
  have := hn.size
  rw [add_mul,one_mul]; omega

variable [Reg A] [Reg B] [Reg C] {U : Sq A}

def rate (c M : ℕ) := 36*(M*(c+3))+27

theorem reflection {M : ℕ} (ht : Tester M) (hn : Limits n q) (hw : width B ≤ c*n) :
    Builds (flipZero (init A (zeros B))) (rate c M*n) (rate c M*q) := by
  have h₁ := Nat.mul_le_mul_left M (hn.incr hw)
  have h₂ := Nat.mul_le_mul_left M (hn.clog hw)
  have h₃ := hn.size
  have h₄ := hn.layers
  apply (workspace_flip ht A B).mono <;> unfold rate <;>
    ring_nf at h₁ h₂ ⊢ <;> omega

theorem gain {U : Sq (A × B)} {M : ℕ} (ht : Tester M) (hn : Limits n q)
    (hu : Builds U (k*n) (k*q)) (hw : width B ≤ c*n) :
    Builds (amplify (init A (zeros B)) U)
      ((9*k+2*rate c M+334)*n) ((9*k+2*rate c M+334)*q) := by
  have hh := reflection (A:=A) ht hn hw
  have h₁ := hn.size
  have h₂ := hn.layers
  exact ((hu.seq (hh.seq (hu.adjoint.seq (hh.seq hu)))).neg).mono
    (by ring_nf; omega) (by ring_nf; omega)

end HexagonV2.Boost
