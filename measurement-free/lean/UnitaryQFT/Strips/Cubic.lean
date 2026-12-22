import UnitaryQFT.Strips.Decay

/-! A row with no selected factors uses its ordinary amplified circuit. The other rows give the linear and cubic terms in the difference of the amplified amplitudes. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Strips

open Calibration Exact
open scoped Real
variable {x y m n p k j h s b d t r a l : ℕ}

open Digits
noncomputable section

open scoped Classical

abbrev Factor (p k : ℕ) := Option (Entry p k)
abbrev Triple (p k : ℕ) := Factor p k × Factor p k × Factor p k
abbrev Row (p k : ℕ) := Option (Entry p k ⊕ Triple p k)

def center (p k h b d n : ℕ) := low k n (ordinary p k h b) d

def localTerm (h b d n : ℕ) : Factor p k → ℂ
  | none => center p k h b d n
  | some u => effect h b d n u

def bill (b : ℕ) : Factor p k → ℕ
  | none => 0
  | some u => amount b u

def emptyRow : Triple p k := (none,none,none)

def cubicTerm (h b d n : ℕ) (u : Triple p k) :=
  localTerm h b d n u.1 * localTerm h b d n u.2.1 * conj (localTerm h b d n u.2.2)

def three (b : ℕ) (u : Triple p k) := bill b u.1 + bill b u.2.1 + bill b u.2.2

def part (h b d n : ℕ) : Row p k → ℂ
  | none => quick p k h b d n
  | some (.inl u) => 3*effect h b d n u/2
  | some (.inr u) => if u = emptyRow then 0 else -cubicTerm h b d n u/2

def length (b : ℕ) : Row p k → ℕ
  | none => 0
  | some (.inl u) => amount b u
  | some (.inr u) => three b u

theorem cube_sum {A : Type} [Fintype A] (f : A → ℂ) :
    (∑ u : A × A × A, f u.1 * f u.2.1 * conj (f u.2.2)) =
      (∑ x, f x) * (∑ x, f x) * conj (∑ x, f x) := by
  simp only [Fintype.sum_prod_type,map_sum,←mul_sum,←sum_mul]

theorem exclude {M A : Type} [AddCommGroup M] [Fintype A] [DecidableEq A] (f : A → M) (z : A) :
    (∑ i, if i = z then 0 else f i) = (∑ i, f i) - f z := by
  have he : f z = ∑ i, if i = z then f i else 0 := by simp
  conv_rhs => rhs;rw [he]
  rw [←sum_sub_distrib]
  exact sum_congr rfl fun i _ => by split <;> simp

variable (q : Ready p k h b d)
include q

theorem sum_local (hn : n ≤ 2^k) :
    ∑ u : Factor p k, localTerm h b d n u = full k n (value p k h b) := by
  rw [Fintype.sum_option]
  simp only [localTerm,sum_effect q hn,rest,center,add_sub_cancel]

theorem part_sum (hn : n ≤ 2^k) :
    ∑ u : Row p k, part h b d n u = target p k h b n := by
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  simp only [part]
  rw [exclude (fun u : Triple p k => -cubicTerm h b d n u/2) emptyRow,←sum_div,←mul_sum,
    sum_effect q hn,←sum_div,sum_neg_distrib]
  have hc := cube_sum (localTerm (p:=p) (k:=k) h b d n)
  rw [sum_local q hn] at hc
  change (∑ u : Triple p k, cubicTerm h b d n u) = _ at hc
  rw [hc]
  simp only [emptyRow,cubicTerm,localTerm,center,quick,ordinary,target,rest,boost]
  ring

end

end Strips

end UnitaryQFT.Preprocessing.Wired
