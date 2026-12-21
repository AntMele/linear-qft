import UnitaryQFT.BitPlans.Raw
import UnitaryQFT.BitPlans.Negate
import UnitaryQFT.BitPlans.Exponent
import UnitaryQFT.BitPlans.Leading

/-! The two counters are exact on every valid key. Invalid keys are rejected regardless of any arithmetic wraparound. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace BitPlans

variable {A B D I : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [Fintype I] [DecidableEq I]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {a b d n m k s : ℕ} {f : A → B} {g : A → D} {h : B → D}

namespace Code

open Encoding.Sparse

variable {valid : Finset (Key a n k)} {height : Key a n k → ℕ}

def weightCode (a n k m : ℕ) :
    Code (fun u : Raw a n k m => (weight (rawKey u) : Word (countWidth m)))
      (315000*(n+1)*(k+1)*(countWidth m+1)) := by
  refine ((seedGroups a n k m).thenDo (panelOrder n k)
    (exponentCode a n k (countWidth m))).weaken ?_
  ring_nf; omega

def thresholdBit (height : Key a n k → ℕ) (u : Raw a n k m) :=
  leading ((rawCount height u)-(weight (rawKey u) : Word (countWidth m))).val u.2.2.2

@[inline] def passes (hc : Code (rawCount (m:=m) height) b) :
    Code (thresholdBit (m:=m) height)
      (b + 320000*(n+1)*(k+1)*(countWidth m+1)+960000*(m+1)*(countWidth m+1)) := by
  let c := (hc.minus (weightCode a n k m)).both (seedWord a n k m)
  let v := c.thenDo (joinOrder (wordOrder (countWidth m)) (wordOrder m)) (above m (countWidth m))
  refine (v.inv.same (v:=thresholdBit height) ?_).weaken ?_
  · intro u; exact Bool.not_not _
  · ring_nf; omega

theorem accept_iff (hb : ∀ x ∈ valid, weight x+2 ≤ height x ∧ height x ≤ m)
    (u : Raw a n k m) :
    (decide ((rawSeed u).1 = 0) && (decide (clean u.2.2.1) &&
      (rawValid valid u && thresholdBit height u))) = acceptsSub valid height u := by
  apply Bool.eq_iff_iff.mpr
  simp only [acceptsSub,decide_eq_true_eq,draw_key,Bool.and_eq_true,rawValid,thresholdBit]
  by_cases hv : rawKey u ∈ valid
  · obtain ⟨hl,hu⟩ := hb _ hv
    have ht := (width_count m).2.1
    have ha : (rawCount height u).val = height (rawKey u) := ZMod.val_natCast_of_lt (by omega)
    have hw : (weight (rawKey u) : Word (countWidth m)).val = weight (rawKey u) :=
      ZMod.val_natCast_of_lt (by omega)
    rw [ZMod.val_sub (by rw [ha,hw];omega),ha,hw]
    simp [rawKey,rawSeed,Encoding.leading]
  · simp [hv]

@[inline] def accepts (hv : Code (rawValid (m:=m) valid) d) (hc : Code (rawCount (m:=m) height) b)
    (hb : ∀ x ∈ valid, weight x+2 ≤ height x ∧ height x ≤ m) :
    Code (acceptsSub (m:=m) valid height)
      (d + b + 800000*(n+1)*(k+1)*(countWidth m+1) + 960000*(m+1)*(countWidth m+1)) := by
  let z := (seedTag a n k m).meet ((seedClean a n k m).meet (hv.meet (passes hc)))
  refine (z.same (accept_iff hb)).weaken ?_
  ring_nf; omega

end Code

end BitPlans

end UnitaryQFT.Preprocessing.Wired
