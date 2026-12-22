import UnitaryQFT.Tiles.Budget
import UnitaryQFT.Tiles.Selection

/-! The acceptance bit combines the degree, the ordered indices, the dyadic prefix coins and the work count. -/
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

def silentCode (a q : ℕ) (u : Wires A (Word q)) :
    Code (fun z => decide (silent a (u.get z))) (7*q+7*a+34000*(a+1)) := by
  let c := u.project (wordOrder q) (liftWidth q a)
  refine ((c.thenDo (wordOrder a) (isZero a)).same
    (v:=fun z => decide (silent a (u.get z))) ?_).weaken (by omega)
  intro x
  apply decide_eq_decide.mpr
  rw [←ZMod.val_eq_zero,ZMod.val_natCast]
  rfl

def silentOne (p q : ℕ) (i : Fin K) :
    Code (fun z : Tape K p q =>
      decide (i.val < degree z → silent (ask p q i.val) (z.2.2.2.2.1 i)))
      (36000*(p+q+2)) := by
  let r := Wires.root (Tape K p q)
  let a := silentCode (ask p q i.val) q (r.snd.snd.snd.snd.fst.idx i)
  refine (((inside p q i).inv.disj a).same
    (v:=fun z => decide (i.val < degree z → silent (ask p q i.val) (z.2.2.2.2.1 i))) ?_).weaken ?_
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    exact or_iff_not_imp_left.trans (by simp only [not_not];rfl)
  · have := ask_short p q i.val;omega

def obey (K p q : ℕ) :
    Code (fun z : Tape K p q => decide (quiet z)) (K*(9*(36000*(p+q+2))+34288)+34100) := by
  let c := every (Index.fin K) (v:=fun (i : Fin K) (z : Tape K p q) =>
    decide (i.val < degree z → silent (ask p q i.val) (z.2.2.2.2.1 i))) (silentOne p q)
  exact c.same (by intro x;apply decide_eq_decide.mpr;simp only [decide_eq_true_eq,quiet])

def gatherCost (K p q : ℕ) := 9000000*(K+1)*(p+q+1)

def check (m : ℕ) (h : K ≤ 2^p) :
    Code (accepted (K:=K) (p:=p) (q:=q) m) (gatherCost K p q) := by
  let r := Wires.root (Tape K p q)
  let a := r.fst.project (wordOrder 6) (isZero 6)
  let d := r.snd.fst.project (wordOrder 6) (isZero 6)
  let i := r.snd.snd.fst.pair r.snd.snd.snd.fst
  let y := i.project (Slot.pickOrder K p) (Slot.sortedCode m K p)
  let t := ((d.inv.meet y).meet (obey K p q)).meet (countCode h)
  refine ((a.inv.disj t).same (v:=accepted m) ?_).weaken ?_
  · intro x;unfold accepted;simp only [ne_eq,decide_not];rfl
  · unfold Slot.pickWidth Slot.sortedCost gatherCost
    ring_nf
    omega

def sourceCode (K p q : ℕ) :
    Code (source (K:=K) (p:=p) (q:=q)) (gatherCost K p q) := by
  let r := Wires.root (Tape K p q)
  let a := r.fst.project (wordOrder 6) (isZero 6)
  let c := vector (Index.fin K) (v:=fun (i : Fin K) (x : Tape K p q) =>
    decide (x.1 = 0) && decide (i.val < degree x)) (fun i => a.meet (inside p q i))
  refine (c.both (r.snd.snd.snd.snd.snd.read (Order.arr (drawPins p q) K))).weaken ?_
  simp only [Index.fin,gatherCost]
  ring_nf
  omega

end Tiles

end UnitaryQFT.Preprocessing.Wired
