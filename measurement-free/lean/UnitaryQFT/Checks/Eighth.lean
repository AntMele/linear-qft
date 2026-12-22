import UnitaryQFT.Checks.Mass

/-! The all-zero value of a three-bit word selects the nonconstant terms. A separate three-bit word contributes a factor seven to the compensating probability. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Checks

open BitPlans BitPlans.Code Order Routing Drawing Multiplicity Sampling
open Distant renaming Counts → Dims
open BitPairs (Streams)
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff


abbrev Random (p : ℕ) := Word 3 × Events.Pad (p+4)
def bits (p : ℕ) := 3*2^(p+4)
def randomOrder (p : ℕ) := joinOrder (wordOrder 3) (wordOrder (bits p))
def pay (n : ℕ) (u : Random p) := u.1 ≠ 0 ∧ silent n u.2
instance (n : ℕ) (u : Random p) : Decidable (pay n u) := by unfold pay;infer_instance

theorem toss (x y : ℂ) : avg (fun u : Word 3 => if u = 0 then x else y) =
    (x+7*y)/8 := by
  have hh (u : Word 3) : (if u = 0 then x else y) = (if u = 0 then x-y else 0)+y := by
    split <;> ring
  simp only [avg_words,hh,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true]
  push_cast
  ring

theorem payment (h : n ≤ bits p) (x : ℂ) :
    avg (fun u : Random p => if pay n u then x else 0) = 7*x/2^(n+3) := by
  rw [avg_pairs]
  have he (u : Word 3) :
      avg (fun v : Events.Pad (p+4) => if pay n (u,v) then x else 0) =
        if u = 0 then 0 else x / 2^n := by
    by_cases hu : u = 0
    · simp [hu,pay,avg_constant]
    · simpa [pay,hu] using silent_avg h x
  simp only [he]
  rw [toss,pow_add]
  ring

theorem upper (h : bits p < n) {k : ℕ} (hc : 4*k ≤ n) : Quotients.limit p ≤ n-k := by
  unfold bits at h
  unfold Quotients.limit
  rw [pow_add] at h ⊢
  omega

theorem covered (p : ℕ) : bits p ≤ 2*2^(p+5) := by
  rw [bits,pow_add,pow_add]
  omega

end Checks

end UnitaryQFT.Preprocessing.Wired
