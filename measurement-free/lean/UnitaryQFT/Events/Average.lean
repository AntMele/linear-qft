import UnitaryQFT.Events.Rows

/-! The row and rank averages reproduce the clipped expansion. The branch with no selected rows is supplied by the ordinary circuit. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Events

open Compact Sampling Strips Digits Lottery Drawing
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


abbrev Coins (m k p : ℕ) := Lottery.Source m k (p+1)
abbrev Pad (p : ℕ) := Word (3*2^p)

variable {y : Form m (s+t)}

def selectedPicks (z : MatrixOf y (Full p s t)) : Stream y p :=
  picksOf (fun i j l => (z i j l).1)

def pointsOf (z : MatrixOf y (Full p s t)) : MatrixOf y (Grid s t) :=
  fun i j l => (z i j l).2

def permit (b : ℕ) (u : ListOf m p k) (v : Pad p) :=
  Lottery.within b u && decide (silent (wanted b u) v)

noncomputable section

def evaluated (h b d : ℕ) (x : Boxes m s t) (u : Stream y p)
    (w : MatrixOf y (Grid s t)) (v : Pad p) :=
  if permit b (restore u) v then rows h b d x u w else 0

def evaluate (h b d : ℕ) (x : Boxes m s t) (z : MatrixOf y (Full p s t)) (v : Pad p) :=
  evaluated h b d x (selectedPicks z) (pointsOf z) v

def conditional (p h b d : ℕ) (x : Boxes m s t) (y : Form m (s+t)) :=
  if eligible p d y then
    avg (fun z : MatrixOf y (Full p s t) => avg (evaluate h b d x z)) else 0

def correction (p h b d : ℕ) (x : Boxes m s t) :=
  avg (fun v : Coins m (s+t) p => if valid v then conditional p h b d x (label v) else 0)

def quickBatch (p h b d : ℕ) (x : Boxes m s t) :=
  ∏ i, quick p (s+t) h b d (volume (x i))

theorem exchange [Fintype A] [Fintype B] (f : A → B → ℂ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  simp only [avg,←sum_div,div_div]
  rw [sum_comm,mul_comm]

theorem reduced (x : Boxes m s t) (u : Stream y p) :
    avg (fun w => avg (evaluated h b d x u w)) =
      avg (paidTrial h b d (volumes x) (restore u)) := by
  rw [exchange]
  apply congrArg avg
  funext v
  change _ = if permit b (restore u) v then adjusted _ _ _ _ _ else 0
  cases hv : permit b (restore u) v <;> simp only [evaluated,hv,Bool.false_eq_true,if_false,
    if_true,avg_constant]
  exact rows_avg x u

theorem conditional_eq (x : Boxes m s t) :
    conditional p h b d x y =
      avg (fun t : MatrixOf y (Choice p) => trial h b d (volumes x) (restore (picksOf t))) := by
  rw [conditional]
  simp only [Lottery.trial,describe_restore]
  cases hy : eligible p d y with
  | false => simp [avg_constant]
  | true =>
    simp only [if_true]
    rw [sample_avg (fun u : Stream y p => avg (paidTrial h b d (volumes x) (restore u)))]
    refine (split_avg (fun u : Stream y p => fun w : MatrixOf y (Grid s t) =>
      avg (evaluated h b d x u w))).trans ?_
    exact sum_congr rfl fun u _ => congrArg (· / 2^rolls (restore u)) (reduced _ _)

theorem corrected (q : Ready p (s+t) h b d) (hb : 2 ≤ b) (hm : m ≤ 2^p)
    (x : Boxes m s t) : quickBatch p h b d x + correction p h b d x =
      clipped p (s+t) h b d (volumes x) := by
  unfold correction
  simp only [conditional_eq]
  rw [weighted q hb hm]
  exact add_sub_cancel _ _

end

end Events

end UnitaryQFT.Preprocessing.Wired
