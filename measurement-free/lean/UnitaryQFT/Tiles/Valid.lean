import UnitaryQFT.Tiles.Level

/-! Count the midpoint only once. The negative direction includes it and the positive direction stops just before it. -/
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

theorem mag_bounds (hq : 0 < q) (u : Point p q) :
    0 < magnitude (clip u) ∧ magnitude (clip u) < 2^q := by
  let i := level (clip u)
  have hc : i < q := clipped u hq
  have hh : 2^(i+1) ≤ 2^q := Nat.pow_le_pow_right (by decide) hc
  rw [pow_succ] at hh
  have he := Nat.mod_lt (clip u).2.2.2.val (by positivity : 0 < 2^i)
  unfold magnitude
  dsimp only [i] at hh he
  omega

theorem mag_val (h : Shape p q b) (u : Point p q) :
    (↑(magnitude (clip u)) : Word q).val = magnitude (clip u) := by
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mag_bounds h.nonzero u).2]

theorem half (hq : 0 < q) : 2^q = 2*2^(q-1) := by
  cases q with
  | zero => omega
  | succ q => exact pow_succ' _ _

def validCode (h : Shape p q b) (z : Wires A (Point p q)) :
    Code (fun x => decide (valid (z.get x))) (370000*q) := by
  let a := magCode h z
  let f (i : ℕ) := a.thenDo (wordOrder q) (ltConst q (2^(q-1)+i))
  let t := z.snd.fst.flag.choose (f 1) (f 0)
  refine (((inRange z).meet t).same (v:=fun x => decide (valid (z.get x))) ?_).weaken ?_
  · intro x
    simp only [mag_val h]
    by_cases hz : level (z.get x) < q
    · have he : clip (z.get x) = z.get x := by simp [clip,hz]
      simp only [valid,hz,true_and,decide_true,Bool.true_and,Wires.snd,Wires.fst,he]
      cases (z.get x).2.1 <;> simp [allowed,half h.nonzero]
      omega
    · simp [valid,hz]
  · have := h.room;omega

def residueCode (h : Shape p q b) (z : Wires A (Point p q)) :
    Code (fun x => (↑(residue q (z.get x).2.1 (magnitude (clip (z.get x)))) : Word q))
      (290000*q) := by
  let a := magCode h z
  let c := Order.selectBy (wordOrder q) z.snd.fst.flag ((constant A q (2^q)).minus a) a
  refine (c.same (v:=fun x => (↑(residue q (z.get x).2.1 (magnitude (clip (z.get x)))) : Word q)) ?_).weaken ?_
  · intro x
    simp only [Wires.fst,Wires.snd,residue]
    split
    · rw [Nat.cast_sub (mag_bounds h.nonzero _).2.le]
    · rfl
  · have := h.room;omega

theorem residue_val (h : Shape p q b) (u : Point p q) :
    (↑(residue q u.2.1 (magnitude (clip u))) : Word q).val =
      residue q u.2.1 (magnitude (clip u)) := by
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
  have := mag_bounds h.nonzero u
  unfold residue;split <;> omega

theorem shorter_val (u : Point p q) (v : Word q) :
    (↑(shorter u v) : Word q).val = shorter u v := by
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
  exact (Nat.mod_lt _ (by positivity)).trans_le
    (Nat.pow_le_pow_right (by decide) (bits_le _ _ _))

end Tiles

end UnitaryQFT.Preprocessing.Wired
