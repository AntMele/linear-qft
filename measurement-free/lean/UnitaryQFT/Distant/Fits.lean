import UnitaryQFT.Distant.Partition

/-! The support check reads each padding entry once. Only the distinguished entry in the second half may be nonzero, and it must fit in the allotted number of distant slots. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Distant

open Probes BitPairs Aligned Multiplicity Grouped
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}


open BitPlans BitPlans.Code Order Routing
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff

def padCheck (x : Counts p) (j : BitPairs.Local p) :=
  if j = origin p then true else decide (rest x j = 0)

def padCode (j : BitPairs.Local p) :
    Code (fun x : Counts p => padCheck x j) (35000*(p+1)) := by
  by_cases h : j = origin p
  · exact ((fixed true (Counts p)).same (by intro;simp [padCheck,h])).weaken (by omega)
  · let t := (Wires.root (Counts p)).idx (numbering p (.inr j))
    refine ((t.project (wordOrder p) (isZero p)).same ?_).weaken (by omega)
    intro x
    rw [padCheck,if_neg h]
    rfl

theorem pad_eq (x : Counts p) : (∀ j, padCheck x j = true) ↔ padded x := by
  simp only [padded,values,ZMod.val_eq_zero]
  constructor
  · intro h j hj
    simpa [padCheck,hj] using h j
  · intro h j
    by_cases hj : j = origin p
    · simp [padCheck,hj]
    · simp [padCheck,hj,h j hj]

def fitsCode (h : Aligned.Ready c p) : Code (fits (p:=p)) (900000*2^p) := by
  let a := every (Index.fin _) (v:=fun j (x : Counts p) => padCheck x j) padCode
  let b := ((Wires.root (Counts p)).idx (special p)).project
    (wordOrder p) (leConst p (globalSlots p))
  refine ((a.meet b).same ?_).weaken ?_
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,pad_eq,fits_iff]
    rfl
  · have hh := Nat.mul_le_mul_left (intervalsOf p) (Panels.wide h)
    have ht := Nat.mul_le_mul_left (intervalsOf p) h.blocks.positive
    have hu := Panels.intervals_ok h
    have hp : p+1 ≤ 2^p := Nat.lt_two_pow_self
    simp only [Index.fin]
    ring_nf at hh ht hu ⊢
    omega

end Distant

end UnitaryQFT.Preprocessing.Wired
