import UnitaryQFT.Tiles.Valid

/-! Each bin contributes a dyadic weight. A threshold test on fresh random bits realizes this weight exactly. -/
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

def amountCode (h : Shape p q b) (z : Wires A (Point p q)) :
    Code (fun x => (↑(price p (level (clip (z.get x)))) : Word b)) (190000*q) := by
  let i := indexCode h z
  let c := i.thenDo (wordOrder b) (ltConst b (2*p+1))
  let t := (constant A b (4*p+3)).minus i
  let y := i.plus (constant A b 1)
  refine ((Order.selectBy (wordOrder b) c t y).same
    (v:=fun x => (↑(price p (level (clip (z.get x)))) : Word b)) ?_).weaken ?_
  · intro x
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (h.clipped_lt _),decide_eq_true_eq,Nat.lt_succ_iff]
    unfold price
    split
    · rw [Nat.cast_sub (by omega)]
    · rw [Nat.cast_add]
  · have := h.dim;have := h.room;omega

def fraction (u : Point p q) (y : Word q) := low (price p (level (clip u))) y

def fractionCode (h : Shape p q b) (z : Wires A (Point p q)) (v : Wires A (Word q)) :
    Code (fun x => (↑(fraction (z.get x) (v.get x)) : Word q)) (220000*q) := by
  refine ((lowCode h.space (amountCode h z) v.word).same
    (v:=fun x => (↑(fraction (z.get x) (v.get x)) : Word q)) ?_).weaken ?_
  · intro x
    have hh := price_le (p:=p) (by have := h.room; omega) (clipped (z.get x) h.nonzero)
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (hh.trans_lt (by have := h.width;have := h.room;omega))]
    rfl
  · have := h.dim;have := h.width;omega

def pay (z : Mark p q) (y : Word q) :=
  !z.1 || (decide (valid z.2) && decide (fraction z.2 y < quota q (magnitude (clip z.2))))

def payCode (h : Shape p q b) (z : Wires A (Mark p q)) (v : Wires A (Word q)) :
    Code (fun x => pay (z.get x) (v.get x)) (1100000*q) := by
  let a := fractionCode h z.snd v
  let t := (Order.earlier a (magCode h z.snd)).meet
    (a.thenDo (wordOrder q) (ltConst q (2^(q/2))))
  refine ((z.fst.flag.inv.disj ((validCode h z.snd).meet t)).same
    (v:=fun x => pay (z.get x) (v.get x)) ?_).weaken ?_
  · intro x
    have hc : ∀ u : Point p q, ∀ y : Word q, (↑(fraction u y) : Word q).val = fraction u y := by
      intro u y
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
      exact lt_of_le_of_lt (Nat.mod_le _ _) (ZMod.val_lt y)
    apply Bool.eq_iff_iff.mpr
    simp [hc,mag_val h,pay,quota,Wires.fst,Wires.snd]
  · have := h.room;omega

noncomputable def toll (z : Mark p q) : ℂ :=
  if z.1 then (if valid z.2 then fee z.2 else 0) else 1

theorem pay_mean (h : Shape p q b) (z : Mark p q) :
    avg (fun y => if pay z y then (1:ℂ) else 0) = toll z := by
  obtain ⟨on,u⟩ := z
  cases on
  · simp [pay,toll,avg_constant]
  by_cases hu : valid u
  · have hh := price_le (p:=p) (by have := h.room;omega) hu.1
    simp only [pay,hu,decide_true,Bool.not_true,Bool.false_or,Bool.true_and,decide_eq_true_eq,
      fraction,clip_id hu,toll,if_true]
    exact coin hh (quota_le (Nat.mod_lt _ (by positivity)) _ _)
  · simp [pay,hu,toll,avg_constant]

end Tiles

end UnitaryQFT.Preprocessing.Wired
