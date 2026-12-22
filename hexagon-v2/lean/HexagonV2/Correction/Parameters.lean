import HexagonV2.Correction.Accuracy

/-!
# Choosing the parameters of the overlapping circuit

For P = 2ˡ, choose the smallest power of two q at least 1024l. Each
of the g overlapping words has an offset of width r = 7q/8.
The last word is unpaired. The QFT error is at most 2⁻⁽ᴾ/⁴⁾.
-/

noncomputable section
namespace HexagonV2.Correction
open HexagonV2.Overlap LinearQFT UnitaryQFT UnitaryQFT.Taylor Finset Matrix
open scoped Real ComplexConjugate Matrix.Norms.L2Operator

variable {q r g : ℕ}

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 600000
attribute [local instance] seqDec

def eighth (l : ℕ) := 2^(7+Nat.clog 2 l)
def overlapCount (l : ℕ) := 2^(l-(10+Nat.clog 2 l))-1
def order (l : ℕ) := 2^l/(40*l)

theorem eighth_bounds {l : ℕ} (hl : 2 ≤ l) :
    128*l ≤ eighth l ∧ eighth l < 256*l := by
  have hp := Nat.clog_pos (by decide : 1 < 2) hl
  have hn := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hl
  have hu := Nat.le_pow_clog (by decide : 1 < 2) l
  have hh : 2^Nat.clog 2 l = 2^((Nat.clog 2 l).pred)*2 := by
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos hp,pow_succ]
  rw [eighth,pow_add]
  omega

theorem word_divides {l : ℕ} (hl : 16 ≤ l) :
    eighth l*8*(overlapCount l+1) = 2^l := by
  have ha : l ≤ 2^(l-10) := by
    induction l,hl using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [show i+1-10=i-10+1 by omega,pow_succ]; omega
  have hb := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ha
  have hz : 0 < 2^(l-(10+Nat.clog 2 l)) := by positivity
  rw [eighth,overlapCount,Nat.sub_add_cancel hz,show (8:ℕ)=2^3 by decide,
    ← pow_add,← pow_add]
  congr 1; omega

theorem width {l : ℕ} (hl : 16 ≤ l) :
    (2^(eighth l*8))^(overlapCount l+1) = 2^(2^l) := by
  rw [← pow_mul,word_divides hl]

theorem count_le (l : ℕ) : overlapCount l ≤ 2^l :=
  (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

/-- The state, unitary and trace-out map are data. Only the finite
cyclic modulus is relabeled, to expose the QFT on p qubits. -/
structure Plan (N : ℕ) [NeZero N] (B : Type) [Fintype B] where
  start : Op (ZMod N) B
  run : Sq B
  drop : Process B (ZMod N)

variable {N N' : ℕ} [NeZero N] [NeZero N'] {B : Type} [Fintype B]

def Plan.cast (h : N=N') (v : Plan N B) : Plan N' B := by subst N'; exact v

def Plan.meets (v : Plan N B) (F : Sq (ZMod N)) (k : ℕ) : Prop :=
  IsIso v.start ∧ IsIso v.run ∧ Discards v.start v.drop ∧
  ‖v.run * v.start - v.start * F‖ ≤ 1/(2:ℝ)^k/2 ∧
  Process.diamond ((Process.single (v.run * v.start)).seq v.drop)
    (Process.single F) ≤ 1/(2:ℝ)^k

theorem Plan.meets_cast (h : N=N') (v : Plan N B) (k : ℕ)
    (he : v.meets (fourier N) k) : (v.cast h).meets (fourier N') k := by
  subst N'
  exact he

abbrev Aux (l : ℕ) := Work (eighth l*8) (eighth l*7) (overlapCount l) (order l) ×
  Fin (2^(2^l+1))

def native (l : ℕ) : Plan ((2^(eighth l*8))^(overlapCount l+1)) (Aux l) :=
  ⟨initAll _ _ _ _ _,unitary _ _ _ _ _,discardAll _ _ _ _ _⟩

def overlapping (l : ℕ) (hl : 16 ≤ l) : Plan (2^(2^l)) (Aux l) :=
  (native l).cast (width hl)

theorem overlapping_accuracy (l : ℕ) (hl : 16 ≤ l) :
    (overlapping l hl).meets (qft (2^l)) (2^l/4) := by
  have ht := (eighth_bounds (l:=l) (by omega)).1
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  rw [← qubit_fourier]
  apply Plan.meets_cast
  exact accuracy (l:=l) (p:=2^l) (d:=order l) (k:=2^l/4) (t:=eighth l)
    (by omega) (by omega) (count_le _) (prescribed_degree _ (by omega)) (by omega)

end HexagonV2.Correction
