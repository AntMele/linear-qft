import HexagonV2.Plug.Pass

/-!
# Final amplification with imperfect subroutines

Reserve two bits of precision for the three short-transform calls
and the polynomial truncation. Amplification uses a single comparison
with a rounded integer.
-/

noncomputable section
namespace HexagonV2.Plug
open HexagonV2.Twice HexagonV2.Checks HexagonV2.Simulation HexagonV2.Overlap
open LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {q g s : ℕ} {η : ℝ}
open HexagonV2.Correction UnitaryQFT.Taylor
variable {r d l p k : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

attribute [local instance] Correction.seqDec

def expanded (D : Device (Work q r g d)) := init _ D.blank * start q r g d

def finish (D : Device (Work q r g d)) (p : ℕ) :
    Plan ((2^q)^(g+1)) ((Work q r g d × D.Work) × Fin (2^(p+1))) where
  start := withPhaseRegister (expanded D) (2^(p+1))
  run := normalizedCircuit (expanded D) D.unitary p
    (acceptance p (Overlap.scalar (2^q) g (2^r)))
  drop := (readRight _ _).seq ((readRight _ _).seq (forget q r g d))

theorem block_error {D : Device (Work q r g d)}
    (h : D.implements (onePass q r g d) (3*(1/2^(p+2))))
    (hl : 1 ≤ l) (hg : g ≤ 2^l) (hq : r + 96*l ≤ q)
    (hd : p+2+1 ≤ 90*l*(d+1)) :
    ‖zeroBlock (expanded D) D.unitary -
      (Overlap.scalar (2^q) g (2^r) : ℂ) • Overlap.fourier ((2^q)^(g+1))‖ ≤ 1/(2:ℝ)^p := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (zeroBlock (start q r g d) (onePass q r g d)) _).trans ?_
  refine (add_le_add (compressed_approx (start_iso hl hg hq d) (Device.sim h))
    (onePass_error hl hg hq hd)).trans ?_
  rw [pow_add]; exact le_of_eq (by ring)

theorem finish_correct {D : Device (Work q r g d)}
    (h : D.implements (onePass q r g d) (3*(1/2^(p+2))))
    (hl : 1 ≤ l) (hg : g ≤ 2^l) (hq : r + 96*l ≤ q)
    (hd : p+2+1 ≤ 90*l*(d+1)) (hk : 2*k+8 ≤ p)
    (hz : Overlap.scalar (2^q) g (2^r) ∈ Set.Icc (1/2:ℝ) 1) :
    (finish D p).meets (Overlap.fourier ((2^q)^(g+1))) k := by
  have hs : IsIso (expanded D) := (init_iso D.blank).mul (start_iso hl hg hq d)
  have he := normalized_joint hs h.actual (fourier_iso ((2^q)^(g+1))) hz (block_error h hl hg hq hd)
  have hN : 0 < (2:ℕ)^(p+1) := by positivity
  have hJ : IsIso (finish D p).start := withPhaseRegister_iso hs hN
  have hU : IsIso (finish D p).run := normalized_iso hs h.actual _ _
  have hD : Discards (finish D p).start (finish D p).drop :=
    ((start_discards hl hg hq d).append (len_basis D.blank)).append (flat_len hN)
  have hb := le_of_sq_le_sq (he.trans (error_rate hk)) (by positivity)
  refine ⟨hJ,hU,hD,hb,?_⟩
  exact (hD.diamond hJ hU (fourier_iso _) hb).trans (le_of_eq (by ring))

end HexagonV2.Plug
