import HexagonV2.Words.Erase
import HexagonV2.Words.Pairs
import HexagonV2.PerWord.Single

/-!
# Amplifying each word in parallel

For each call to the product phase we use a new set of private qubits.
Each round of amplitude amplification triples the preceding error bound.
-/

noncomputable section
namespace HexagonV2.Words
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Simulation HexagonV2.Twice HexagonV2.Checks
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype W] [DecidableEq W] [Reg W]
  {I : Type} [Fintype I] [DecidableEq I] {F G : Sq A}
  {q k K l u g s p a b d : ℕ} {η ε : ℝ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


open HexagonV2.Erase HexagonV2.Arithmetic

open HexagonV2.Boost HexagonV2.Correction HexagonV2.PerWord
variable {c r : ℕ} {z : ℝ}

theorem Batch.neg (h : Batch I q F k η) (hq : 0 < q) :
    Batch I q (-F) (k+334) η := by
  have hn : IsIso (-(1 : Sq A)) := by
    apply isIso_gram
    simp
  have hb : Builds (-(1 : Sq A)) (334*q) (334*q) :=
    (Physical.identity A).neg.mono (by omega) (by omega)
  simpa only [neg_mul,Matrix.one_mul,add_zero] using h.seq (Batch.direct I hn hb)

theorem Batch.amplified {U : Sq (A × B)} (hu : Batch I q U k η) (H : Control)
    (hn : Limits q q) (hw : width B ≤ c*q) :
    Batch I q (amplify (init A (zeros B)) U) (9*k+2*rate c H.M+334) (η+η+η) := by
  have h := Batch.direct I (flipZero_iso (init_iso _)) (reflection (A:=A) H.tests hn hw)
  have he := (hu.seq (h.seq (hu.adjoint.seq (h.seq hu)))).neg hn.layers
  exact he.mono (by omega) (by linarith)

theorem Batch.prepare {U : Sq (A × B)} (hu : Batch I q U k η) (H : Control)
    (hn : Limits q q) (hp : p+1 ≤ c*q) (a : ℕ) :
    Batch I q (ordinary (p+1) (applyPhase U (signs p a))) (applyRate H c k) η := by
  have hq := hn.layers
  have hw : Builds (Shifts.wordHadamards (p+1)) ((9*c)*q) ((9*c)*q) :=
    (word_hadamards _).mono (by rw [mul_assoc]; omega) (by rw [mul_assoc]; omega)
  have had := ((Batch.direct I (Shifts.wordHadamards_gates _).iso hw).right B).right A
  have hc := Batch.direct I (diagonal_iso (fun _ => fourPhase_unit _ _ _ _))
    (coin_cost H hn hp a)
  have ht := (hu.tensor hc).reorder (Wiring.assoc A B (Word (p+1))).symm
  rw [coin_changes,coin_word]
  exact (had.seq (ht.seq had.adjoint)).mono (by unfold applyRate; omega) (by simp)

theorem Batch.per_word {U : Sq (A × B)} (hu : Batch I q U k η) (H : Control)
    (hn : Limits q q) (hw : width B ≤ c*q) (hp : p+1 ≤ c*q) (z : ℝ) :
    Batch I q (PerWord.one U (zeros B) p z) (boostRate H c k) (η+η+η) := by
  have he : width (B × Word (p+1)) ≤ (c+c)*q := by
    rw [width_prod,width_word,add_mul]; omega
  rw [PerWord.one,ordinary_normalized,← zeros_word (p+1),← zeros_prod]
  exact (hu.prepare H hn hp (acceptance p z)).amplified H hn he

end HexagonV2.Words
