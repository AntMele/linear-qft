import UnitaryQFT.Banks.Pins

/-! Each scan applies a word transform, one product layer and the inverse word transform. Swapping the two arrays selects the other scan. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Banks

open Twirl Layer Outer Calibration Words WordLayers
variable {A B : Type} {q p a b n m k r g j : ℕ} {d e : ℝ}

open Shifts

abbrev Products (q k : ℕ) (e : ℝ) (j : ℕ) :=
  Wide.Net (Batch.ideal (I:=Fin (2*(k+1))) (s:=2*q)) e j

variable {c : Circuit (W q k)} {v : Products q k e j}


def coupleAt (v : Products q k e j) (t : Read (W q k) (W q k)) : Circuit (Twin q k) :=
  pullList (Wide.batchPins (2*(k+1)) (2*q))
    (access (preparePins q k t) (double (k+1) (2*(k+1)) q)) v.circuit

def stepAt (c : Circuit (W q k)) (v : Products q k e j)
    (t : Read (W q k) (W q k)) : Circuit (Twin q k) :=
  let u := left c (W q k)
  seq (seq u (coupleAt v t)) (adj u)

def scanCost (q k g j : ℕ) := 8*g+j+196*(q*(2*(k+1)))

theorem step_size (hc : Size c g) (v : Products q k e j) (t : Read (W q k) (W q k)) :
    Size (stepAt c v t) (scanCost q k g j) := by
  have ha := hc.left (W q k)
  refine ((ha.seq (pullList_size v.cost _ _)).seq ha.adj).mono ?_
  simp only [Index.fin,scanCost]
  exact le_of_eq (by ring)

theorem step_ok (he : q/2+q/2 = q) (hc : Close c (transforms q k) d)
    (v : Products q k e j) {t : Read (W q k) (W q k)} {f : W q k → W q k} (ht : Reads t f) :
    Close (stepAt c v t) (WordLayers.layer f) (d+e+d) := by
  have hx := (double_ok (k+1) (2*(k+1)) q).comp (prepare_ok ht)
  have hy : Close (coupleAt v t) (phases f) e := by
    rw [←diagonal_eq he]
    exact of_diagonal ((Wide.Net.pull v (Wide.batchPins _ _) _ hx).works)
  have hi := (transforms_iso q k).onLeft (W q k)
  have hl := hc.left (W q k)
  rw [WordLayers.layer,Matrix.mul_assoc]
  exact (hl.seq hy (iso_op_le hi)).seq hl.adj (iso_op_le ((phases_iso _).mul hi))

def oddAt (c : Circuit (W q k)) (v : Products q k e j) : Circuit (Pairs q k) :=
  view (stepAt c v (readsId _)) (Layer.sep (k+1) (Word q) (Word q))

def evenAt (c : Circuit (W q k)) (v : Products q k e j) : Circuit (Pairs q k) :=
  view (stepAt c v (successor q k))
    ((Words.exchange (W q k)).trans (Layer.sep (k+1) (Word q) (Word q)))

theorem odd_ok (he : q/2+q/2 = q) (hc : Close c (transforms q k) d) (v : Products q k e j) :
    Close (oddAt c v) (scanPairs (oddLocal q k false) (k+1)) (d+e+d) := by
  rw [odd_eq]
  exact (step_ok he hc v (reads_id _)).view _ _ (by rintro x (i|i) <;> rfl)

theorem even_ok (he : q/2+q/2 = q) (hc : Close c (transforms q k) d) (v : Products q k e j) :
    Close (evenAt c v) (scanPairs (evenLocal q k) (k+1)) (d+e+d) := by
  rw [even_eq]
  exact (step_ok he hc v (successor_ok _ _)).view _ _ (by rintro x (i|i) <;> rfl)

def finish (c : Circuit (W q k)) : Circuit (Pairs q k) :=
  let t := left c (W q k)
  view (seq t (view t (Words.exchange _))) (Layer.sep (k+1) (Word q) (Word q))

theorem finish_ok (hc : Close c (transforms q k) d) :
    Close (finish c) (finalWords q k) (d+d) := by
  have ha := hc.left (W q k)
  have hb := ha.view (Equiv.prodComm _ _) (Words.exchange _) (by rintro x (i|i) <;> rfl)
  rw [final_eq]
  exact (ha.seq hb (iso_op_le ((transforms_iso q k).onLeft _))).view _ _
    (by rintro x (i|i) <;> rfl)

end Banks

end UnitaryQFT.Preprocessing.Wired
