import UnitaryQFT.Lottery.Payment

/-! After accounting for all sampled bits, a final test on a zero prefix supplies the remaining negative power of two. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Lottery

open Compact Sampling Strips Digits
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


noncomputable section
open scoped Classical

def adjust (h b d n : ℕ) (u : Row p k) :=
  Strips.part h b d n u * 2^Strips.length b u / 2^extra (shape u)

def adjusted (h b d : ℕ) (f : Fin m → ℕ) (u : ListOf m p k) :=
  ∏ i, adjust h b d (f i) (u i)

def wanted (b : ℕ) (u : ListOf m p k) := total b u - used u

def paidTrial (h b d : ℕ) (f : Fin m → ℕ) (u : ListOf m p k) (v : Word (3*2^p)) :=
  if within b u && decide (silent (wanted b u) v) then adjusted h b d f u else 0

def trial (h b d : ℕ) (f : Fin m → ℕ) (u : ListOf m p k) :=
  if eligible p d (describe u) then avg (paidTrial h b d f u) else 0

theorem adjusted_eq (f : Fin m → ℕ) (u : ListOf m p k) :
    adjusted h b d f u = amplitude h b d f u * 2^total b u / 2^overhead (describe u) := by
  simp only [adjusted,adjust,amplitude,prod_div_distrib,prod_mul_distrib,
    prod_pow_eq_pow_sum,overhead,describe,total]

theorem paid_avg (f : Fin m → ℕ) (u : ListOf m p k) :
    avg (paidTrial h b d f u) / 2^(rolls u + fee (p+1) (describe u)) =
      if within b u then amplitude h b d f u else 0 := by
  unfold paidTrial
  cases hw : within b u with
  | false => simp [avg_constant]
  | true =>
    have hh := hw
    simp [within] at hh
    have hl : wanted b u ≤ 3*2^p := (Nat.sub_le _ _).trans hh.2
    have he : overhead (describe u) + wanted b u + (rolls u + fee (p+1) (describe u))
        = total b u := by unfold wanted used at *; omega
    simp only [Bool.true_and,decide_eq_true_eq,if_true]
    rw [silent_avg hl, adjusted_eq,div_div,div_div,←pow_add,←pow_add,←add_assoc,he]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num))

variable (q : Ready p k h b d) {f : Fin m → ℕ}

include q in
theorem accepted (hb : 2 ≤ b) (u : ListOf m p k) :
    trial h b d f u / 2^(rolls u + fee (p+1) (describe u)) =
      if u = ordinary m p k then 0 else
        if total b u ≤ 3*2^p then amplitude h b d f u else 0 := by
  rw [trial,ite_div,zero_div,paid_avg]
  by_cases hu : u = ordinary m p k
  · have hp := (pop_zero _).mpr hu
    rw [if_pos hu]
    simp [eligible,pop_eq,hp]
  rw [if_neg hu]
  by_cases hn : amplitude h b d f u = 0
  · simp [hn]
  by_cases ht : total b u ≤ 3*2^p
  · obtain ⟨hl,hr⟩ := included q hb hu hn ht
    simp [ht,hl,hr]
  · simp [within,ht]

include q in
theorem weighted (hb : 2 ≤ b) (hm : m ≤ 2^p) (f : Fin m → ℕ) :
    avg (fun z : Source m k (p+1) => if valid z then
      avg (fun t : MatrixOf (label z) (Choice p) => trial h b d f (restore (picksOf t)))
      else 0) = clipped p k h b d f - ∏ i, quick p k h b d (f i) := by
  have hw : m < 2^(p+1) := by
    rw [pow_succ]
    have : 0 < 2^p := by positivity
    omega
  rw [trial_avg hw (trial h b d f)]
  simp only [accepted q hb]
  rw [exclude (fun u : ListOf m p k => if total b u ≤ 3*2^p then amplitude h b d f u else 0)
    (ordinary m p k)]
  simp [clipped, ordinary, total, Strips.length, amplitude,Strips.part]

end

end Lottery

end UnitaryQFT.Preprocessing.Wired
