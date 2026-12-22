import UnitaryQFT.Events.Factor

/-! One row combines a short phase, a linear correction, or three correction factors. In the cubic term the third factor is conjugated. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Events

open Compact Sampling Strips Digits Lottery Drawing
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


noncomputable section
open scoped Classical

def turn (i : Fin 3) (z : ℂ) := if i = 2 then conj z else z

theorem turn_mul (i : Fin 3) (x y : ℂ) : turn i (x*y) = turn i x * turn i y := by
  by_cases hi : i = 2 <;> simp [turn,hi]

theorem turn_prod [Fintype I] (i : Fin 3) (x : I → ℂ) :
    turn i (∏ j, x j) = ∏ j, turn i (x j) := by
  by_cases hi : i = 2 <;> simp [turn,hi]

theorem turn_avg [Fintype I] (i : Fin 3) (x : I → ℂ) :
    avg (fun z => turn i (x z)) = turn i (avg x) := by
  by_cases hi : i = 2 <;> simp [avg,turn,hi]

def live : Label k → Fin 3 → Bool
  | none, _ => false
  | some (.inl _), i => decide (i = 0)
  | some (.inr _), _ => true

def mix {p : ℕ} (h b d : ℕ) (x : Grid s t) : Label (s+t) → ℂ
  | none => quick p (s+t) h b d (volume x)
  | some (.inl _) => 3/4
  | some (.inr u) => if u = (none,none,none) then 0 else -1/2

def localHead {p : ℕ} (h b d : ℕ) (x : Grid s t) (u : Label (s+t))
    (i : Fin 3) (r : Report (s+t)) :=
  if live u i then initial (p:=p) h b d x (tickets u i) r else 1

def front {p : ℕ} (h b d : ℕ) (x : Grid s t) (u : Label (s+t))
    (r : Fin 3 → Report (s+t)) :=
  mix (p:=p) h b d x u * ∏ i, turn i (localHead (p:=p) h b d x u i (r i))

abbrev Points (s t : ℕ) (u : Label (s+t)) := ∀ i, Fin (size (tickets u i)) → Grid s t

def row (h b d : ℕ) (x : Grid s t) {u : Label (s+t)}
    (z : Payload p u) (v : Points s t u) :=
  front (p:=p) h b d x u (fun i => report (z i) (v i)) *
    ∏ i, turn i (responsesAt h b x (z i) (v i))

def localValue (h b d : ℕ) (x : Grid s t) (u : Label (s+t)) (i : Fin 3)
    (z : Sequence p (size (tickets u i))) :=
  if live u i then
    localTerm h b d (volume x) (Lottery.attach p (tickets u i) z) *
      2^Strips.bill b (Lottery.attach p (tickets u i) z) / 2^skipped (tickets u i)
    else 1

theorem dead (u : Label k) (i : Fin 3) (hi : live u i = false) :
    tickets u i = none := by
  rcases u with _|j|u <;> fin_cases i <;> first | rfl | contradiction

theorem row_local (x : Grid s t) (u : Label (s+t)) (i : Fin 3)
    (z : Sequence p (size (tickets u i))) :
    avg (fun v => localHead (p:=p) h b d x u i (report z v) * responsesAt h b x z v) =
      localValue h b d x u i z := by
  cases hi : live u i with
  | false =>
    have hv (l : ℕ) (hl : l = 0) (z : Sequence p l) (v : Fin l → Grid s t) :
        responsesAt h b x z v = 1 := by subst l; simp [responsesAt]
    have hl := congrArg size (dead u i hi)
    simp only [localHead,hi,Bool.false_eq_true,if_false,localValue,hv _ hl z,
      one_mul, avg_constant]
  | true =>
    simp only [localHead,localValue,hi,if_true]
    exact one_avg x (tickets u i) z

theorem row_prod (x : Grid s t) (u : Label (s+t)) (z : Payload p u) :
    avg (row h b d x (u:=u) z) =
      mix (p:=p) h b d x u * ∏ i, turn i (localValue h b d x u i (z i)) := by
  unfold row front
  simp only [mul_assoc, ←prod_mul_distrib,←turn_mul,avg_mul]
  rw [avg_prod (X:=fun i => Fin (size (tickets u i)) → Grid s t)
    (fun i v => turn i (localHead (p:=p) h b d x u i (report (z i) v) *
      responsesAt h b x (z i) v))]
  simp only [turn_avg, row_local]

end

end Events

end UnitaryQFT.Preprocessing.Wired
