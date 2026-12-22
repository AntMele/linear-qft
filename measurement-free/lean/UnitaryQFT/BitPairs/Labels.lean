import UnitaryQFT.BitPairs.All
import UnitaryQFT.Circle.Average

/-! Each slot chooses two addresses and one of three signed bit products. The fourth value of the two tag bits contributes zero. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace BitPairs

open Taylor
variable {p q r a b s t i j w n G F H P d m u k N : ℕ}


abbrev Kind := Bool × Bool
abbrev Label (p : ℕ) := Word p × Word p × Kind
abbrev Streams := (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool)

def labelPins (p : ℕ) := joinOrder (wordOrder p)
  (joinOrder (wordOrder p) (joinOrder boolOrder boolOrder))

def select (z : Streams) (t : Kind) :=
  if t.1 then z.2.2 else if t.2 then z.2.1 else z.1

def valid (q F : ℕ) (short : Bool) (s t : ℕ) (x : Label p) :=
  !(x.2.2.1 && x.2.2.2) && decide (x.1.val < s) && decide (x.2.1.val < t) &&
    member q F short x.1.val x.2.1.val

def distance (x : Label p) := exponent x.1.val x.2.1.val
noncomputable def sign (h : Kind) : ℂ := if h.1 then -Complex.I else Complex.I

noncomputable def ticket (q F : ℕ) (short : Bool) (s t : ℕ) (X Y : Streams) (x : Label p) :=
  if valid q F short s t x then sign x.2.2 * pair (distance x)
    (select X x.2.2 x.2.1.val) (select Y x.2.2 x.1.val) else 0

noncomputable def triple (q F : ℕ) (short : Bool) (X Y : Streams) (i j : ℕ) :=
  Complex.I * (piece q F short X.1 Y.1 i j + piece q F short X.2.1 Y.2.1 i j -
    piece q F short X.2.2 Y.2.2 i j)

theorem kinds (q F : ℕ) (short : Bool) (s t : ℕ) (X Y : Streams) (i j : Word p) :
    (∑ k : Kind, ticket q F short s t X Y (i,j,k)) =
      if i.val < s ∧ j.val < t then triple q F short X Y i.val j.val else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,ticket,valid,sign,select,distance,triple,piece]
  by_cases hi : i.val < s <;> by_cases hj : j.val < t <;>
    cases member q F short i.val j.val <;> simp [hi,hj]
  ring

theorem leading_sum (h : s ≤ 2^p) (f : ℕ → ℂ) :
    (∑ x : Word p, if x.val < s then f x.val else 0) = ∑ i ∈ range s, f i := by
  rw [Series.Parts.word_sum (fun i => if i < s then f i else 0),←sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  omega

theorem labels (q F : ℕ) (short : Bool) (hs : s ≤ 2^p) (ht : t ≤ 2^p) (X Y : Streams) :
    (∑ x : Label p, ticket q F short s t X Y x) =
    Complex.I * (block q F short s t X.1 Y.1 + block q F short s t X.2.1 Y.2.1 -
      block q F short s t X.2.2 Y.2.2) := by
  rw [Fintype.sum_prod_type]
  have hi (i : Word p) :
      (∑ z : Word p × Kind, ticket q F short s t X Y (i,z)) =
      if i.val < s then ∑ j ∈ range t, triple q F short X Y i.val j else 0 := by
    rw [Fintype.sum_prod_type]
    simp only [kinds]
    by_cases h : i.val < s
    · simp only [h,true_and,if_true]
      exact leading_sum ht _
    · simp [h]
  simp only [hi]
  rw [leading_sum hs (fun i => ∑ j ∈ range t, triple q F short X Y i j)]
  simp only [triple,block,←mul_sum,sum_sub_distrib,sum_add_distrib]

end BitPairs

end UnitaryQFT.Preprocessing.Wired
