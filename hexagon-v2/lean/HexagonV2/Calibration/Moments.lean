import HexagonV2.Calibration.Bisection
import HexagonV2.Calibration.Physical
import HexagonV2.Checks.Seeds
import HexagonV2.Erase.ReadingRate

/-!
# Simulating the two single-word averages

The input to the gate list has `s` data wires and `a` auxiliary wires, in that order.
To test coherence we keep only the clean auxiliary configuration. To
test the reader we sum over all auxiliary configurations after reading.
-/

namespace HexagonV2.Calibration
open LinearQFT UnitaryQFT HexagonV2.Correction Finset

open UnitaryQFT.Preprocessing HexagonV2.Checks HexagonV2.Twice HexagonV2.Erase
open scoped ComplexConjugate

variable {s n a p k : ℕ}

def total {A : Type} (f : A → Rad n) : List A → Rad n
  | [] => Rad.rat 0
  | i::is => f i + total f is

theorem total_val {A : Type} [DecidableEq A] (f : A → Rad n)
    (l : List A) (hl : l.Nodup) :
    (total f l).val = ∑ i ∈ l.toFinset, (f i).val := by
  induction l with
  | nil => simp [total,Rad.val_rat]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    simp [total,ih hl.2,hl.1]

def byWord (f : Word s → Rad n) : Rad n := total f (words s)

theorem byWord_val (f : Word s → Rad n) :
    (byWord f).val = ∑ x, (f x).val := by
  rw [byWord,total_val _ _ (words_nodup _), ExactGram.full mem_words]

def squared (z : Scalar n) : Rad n := z.re*z.re + z.im*z.im

theorem squared_val (z : Scalar n) : (squared z).val = ‖z.val‖^2 := by
  simp [squared,Complex.sq_norm,Complex.normSq_apply,Scalar.val]

def times (z : Rad n) : ℕ → Rad n
  | 0 => Rad.rat 1
  | k+1 => times z k * z

theorem times_val (z : Rad n) (k : ℕ) : (times z k).val = z.val^k := by
  induction k with
  | zero => simp [times,Rad.val_rat]
  | succ k ih => rw [times,Rad.val_mul',ih,pow_succ]

def place (x : Word s × Word a) (i : Fin (s+a)) : Bool :=
  Sum.elim (fun j : Fin s => x.1.val.testBit j.val)
    (fun j : Fin a => x.2.val.testBit j.val) (finSumFinEquiv.symm i)

def entry (gs : List (Gate (s+a))) (x y : Word s × Word a) :=
  exactRun (Nat.succ_pos s) gs (place x) (place y)

theorem entry_val (gs : List (Gate (s+a))) (x y : Word s × Word a) :
    (entry gs x y).val = wordUnit gs x y := by
  rw [entry,exactRun_val]
  rfl

def overlap (gs : List (Gate (s+a))) (x : Word s) (c : Word a) :=
  ExactGram.sum (fun y => (exactQft s y x).conj.mul (entry gs (y,0) (x,c))) (words s)

theorem overlap_val (gs : List (Gate (s+a))) (x : Word s) (c : Word a) :
    (overlap gs x c).val = amplitudes (qft s) 0 (wordUnit gs) x (x,c) := by
  rw [overlap,ExactGram.val_sum _ _ (words_nodup _),ExactGram.full mem_words,amplitudes_entry]
  simp [entry_val]

def mean (f : Word s → Rad n) : Rad n := Rad.rat ((2^s:ℚ)⁻¹) * byWord f

theorem mean_val (f : Word s → Rad n) :
    (mean f).val = avg (fun x => (f x).val) := by
  simp [mean,byWord_val,Rad.val_rat,avg,Word,ZMod.card]

def mu (gs : List (Gate (s+a))) : Rad (s+1) :=
  mean (fun x => squared (overlap gs x 0))

def pbar (gs : List (Gate (s+a))) : Rad (s+1) :=
  mean (fun x => byWord (fun c => squared (overlap gs x c)))

theorem mu_val (gs : List (Gate (s+a))) :
    (mu gs).val = meanProb 0 (wordUnit gs) := by
  simp only [mu,mean_val,squared_val,overlap_val,amplitudes_coordinate,meanProb,agree]

theorem pbar_val (gs : List (Gate (s+a))) :
    (pbar gs).val = avg (singleHit 0 (wordUnit gs)) := by
  simp only [pbar,mean_val,byWord_val,squared_val,overlap_val]
  rfl

theorem pbar_reader (gs : List (Gate (s+a))) :
    (pbar gs).val = avg (hit (copies Unit (wordUnit gs)) (fun _ => 0)) := by
  rw [average_hit,Fintype.card_unit,pow_one,pbar_val]

def batch (gs : List (Gate (s+a))) (k : ℕ) := times (mu gs) (2*k)

theorem batch_val (gs : List (Gate (s+a))) (k : ℕ) :
    (batch gs k).val = meanProb 0 (wordUnit gs) ^ (2*k) := by
  rw [batch,times_val,mu_val]

def cubicAt (p a : ℕ) (z : Rad n) : Rad n :=
  let x := Rad.rat ((a:ℚ)/2^p) * z
  Rad.rat 3 * x - Rad.rat 4 * times x 3

theorem cubicAt_val (p a : ℕ) (z : Rad n) :
    (cubicAt p a z).val = amplitude p a z.val := by
  simp [cubicAt,Rad.val_rat,times_val,amplitude,PerWord.gain,fraction]

/-- First the one-word cutoff, then the exact coefficient of the entire
batch, using that very cutoff. -/
def boosted (gs : List (Gate (s+a))) (p k : ℕ) : Rad (s+1) :=
  let z := pbar gs
  times (cubicAt p (cutoff p z) z) k

theorem boosted_val (gs : List (Gate (s+a))) (p k : ℕ)
    (hz : avg (singleHit 0 (wordUnit gs)) ∈ Set.Icc (1/2:ℝ) 1) :
    (boosted gs p k).val = PerWord.gamma p (avg (singleHit 0 (wordUnit gs))) ^ k := by
  rw [boosted,times_val,cubicAt_val,cutoff_eq p (by rw [pbar_val]; exact hz),pbar_val]
  rfl

end HexagonV2.Calibration
