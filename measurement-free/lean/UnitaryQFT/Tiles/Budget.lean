import UnitaryQFT.Tiles.Tape

/-! A single nonoverflowing sum counts the leading samples and both lists of geometric factors, before any replication. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Tiles

open BitPlans Drawing Wide Inner
variable {q p l k m n d s r a b i j K H g w : ℕ} {δ ε : ℝ} {A B D I : Type}

open Crossing Sampling BitPlans.Code Routing Inverse
variable [Reg A] [Fintype A] [DecidableEq A]

def inside (p q : ℕ) (i : Fin K) :
    Code (fun z : Tape K p q => decide (i.val < degree z)) (35000*(p+1)) := by
  let z := Wires.root (Tape K p q)
  let a := z.snd.snd.fst.project (wordOrder p) (ltConst p i.val)
  refine (a.inv.same (v:=fun x => decide (i.val < degree x)) ?_).weaken (by omega)
  intro x;apply Bool.eq_iff_iff.mpr;simp [degree,z,Wires.root,Wires.fst,Wires.snd,Nat.lt_succ_iff]

def line (x : Tape K p q) (i : Fin K) := if i.val < degree x then cells (field x i) else 0

def lineCode (p q : ℕ) (i : Fin K) :
    Code (fun z : Tape K p q => (↑(line z i) : Slot.Count p)) (150000*(p+1)) := by
  let r := Wires.root (Tape K p q)
  let z := (r.snd.snd.snd.snd.snd.idx i).snd
  let a := inside (K:=K) p q i
  let first := Slot.chooseWord a z.fst.word (Slot.width p) 1
  let second := Slot.chooseWord a z.snd.word (Slot.width p) 0
  refine ((first.plus second).same (v:=fun x => (↑(line x i) : Slot.Count p)) ?_).weaken ?_
  · intro x
    rw [←Nat.cast_add]
    by_cases he : i.val < degree x
    · simp [he,line,cells,field,z,r,Wires.idx,Wires.fst,Wires.snd,Wires.root,add_comm]
    · simp [he,line]
  · unfold Slot.width;omega

theorem bill_fits (h : K ≤ 2^p) (z : Tape K p q) : bill z < 2^Slot.width p := by
  have he (i : Fin K) : line z i ≤ 2^(p+1) := by
    have := ZMod.val_lt (field z i).2.1
    have := ZMod.val_lt (field z i).2.2
    rw [pow_succ]
    unfold line cells;split <;> omega
  calc
    _ ≤ ∑ _i : Fin K, 2^(p+1) := sum_le_sum fun i _ => he i
    _ = K*2^(p+1) := by simp
    _ ≤ 2^p * 2^(p+1) := Nat.mul_le_mul_right _ h
    _ < _ := by
      rw [←pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by unfold Slot.width;omega)

def countCode (h : K ≤ 2^p) :
    Code (fun z : Tape K p q => decide (bill z ≤ K)) (2000000*(K+1)*(p+1)) := by
  let a := Slot.tally (f:=fun i (z : Tape K p q) => (↑(line z i):Slot.Count p)) (lineCode p q)
  let v := a.thenDo (wordOrder (Slot.width p)) (ltConst (Slot.width p) (K+1))
  refine (v.same (v:=fun z => decide (bill z ≤ K)) ?_).weaken ?_
  · intro z
    rw [Slot.tally_eq (line z),ZMod.val_natCast,Nat.mod_eq_of_lt (show ∑ i, line z i < 2^Slot.width p from bill_fits h z)]
    exact decide_eq_decide.mpr Nat.lt_succ_iff
  · unfold Slot.cost Slot.width
    ring_nf
    omega

end Tiles

end UnitaryQFT.Preprocessing.Wired
