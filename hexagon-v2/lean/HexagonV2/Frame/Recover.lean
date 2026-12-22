import HexagonV2.Frame.Compress
import HexagonV2.Plug.Parameters

/-!
# From a corrected layer to a circuit on all input qubits

Both the inverse offset Fourier transform and the normalization are
accounted for. The only input to this reduction is an approximation to
the corrected zero block.
-/

noncomputable section
namespace HexagonV2.Frame
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t : ℕ} {η ε : ℝ}
open HexagonV2.Arrange HexagonV2.Simulation HexagonV2.Correction HexagonV2.Twice


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


open HexagonV2.Boost
open scoped Matrix.Norms.L2Operator

def restored (q t g : ℕ) := (7/8:ℂ) • projected q t g

theorem scalar_compress (q t g : ℕ) :
    Correction.compress (2^t) (restored q t g) =
      (Overlap.scalar (2^q) g (2^t):ℂ) • Overlap.fourier ((2^q)^(g+1)) := by
  rw [restored,Correction.compress,Matrix.smul_mul,Matrix.mul_smul,← Correction.compress,
    compress_projected,smul_smul]
  simp [Overlap.scalar]

theorem identify {η : ℝ} (h : Approx (Overlap.fourier ((2^q)^(g+1))) a b η) :
    Approx (qft (q*(g+1))) a b η := by
  have hh := h.change (binary_layout q (g+1)).symm
  have he : ∀ {M N : ℕ} [NeZero M] [NeZero N] (e : M=N),
      (Overlap.fourier M).submatrix (ZMod.ringEquivCongr e).symm.toEquiv
        (ZMod.ringEquivCongr e).symm.toEquiv = Overlap.fourier N := by
    intro M N _ _ e
    subst N
    ext x y
    simp
  rw [← qubit_fourier,← he (pow_mul 2 q (g+1)).symm]
  exact hh

def recoverRate (H : Control) (c k : ℕ) := HexagonV2.Words.embedRate H 2 (c+7*k+80)

theorem recover (H : Control) (h : Close (restored q t g)
    (c*(q*(g+1))) (c*q) η) (hf : Close (Correction.forward (2^q) g)
    (k*(q*(g+1))) (k*q) ε)
    (hq : 8 ≤ q) (ht : t ≤ q) (hg : g+1 ≤ 2^q)
    (hz : Overlap.scalar (2^q) g (2^t) ∈ Set.Icc (1/2:ℝ) 1)
    (hr : 2*r+7 ≤ 2*(q*(g+1))) (he : η+ε ≤ 1/2^(2*r+6)) :
    Approx (qft (q*(g+1))) (recoverRate H c k*(q*(g+1))) (recoverRate H c k*q) (1/2^r) := by
  obtain ⟨_,V,hv,he'⟩ := remove_offsets ht h hf
  have hv' : Builds V ((c+7*k+80)*(q*(g+1))) ((c+7*k+80)*q) := by
    have hh := Nat.mul_le_mul_left g ht
    exact hv.mono (by have hp : g*t ≤ q*g := hh.trans_eq (mul_comm g q); ring_nf; omega) (by ring_nf; omega)
  rw [scalar_compress] at he'
  have hn : Limits (q*(g+1)) q := by
    rw [mul_comm q]
    exact Limits.batch (by omega) (by omega) hg
  exact identify (hv'.normalize H hn (fourier_iso _) hr hz (he'.trans he))

end HexagonV2.Frame
