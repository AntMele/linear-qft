import UnitaryQFT.Probes.Distance

/-! The skipped pairs start half a word beyond the current word. A fixed shift of the address gives the start of this word and the comparison uses three extra bits. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Probes

open BitPairs BitPlans BitPlans.Code Order Routing
variable {p q b a w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}


theorem left_end (h : 2^a ≤ 2^p) (i : Word p) :
    (↑(i.val / 2^a * 2^a) + (↑(2^a+2^a/2:ℕ) : Word (p+3))).val =
      2^a*(i.val/2^a)+2^a+2^a/2 := by
  rw [←Nat.cast_add,ZMod.val_natCast,Nat.mod_eq_of_lt,mul_comm (i.val / _),add_assoc]
  have hi := ZMod.val_lt i
  have hd := Nat.div_mul_le_self i.val (2^a)
  rw [pow_add]
  omega

def skippedCode (h : 2^a ≤ 2^p) :
    Code (fun x : Label p => skipped (2^a) x.1.val x.2.1.val) (12000*(p+1)) := by
  let z := Wires.root (Label p)
  let i := z.fst.project (wordOrder p) (Tiles.translate p (p+3) a a)
  let t := i.plus (number (2^a+2^a/2) (p+3) (Label p))
  let j := z.snd.fst.project (wordOrder p) (liftWidth p (p+3))
  let w := wordOrder (p+3)
  refine (((j.both t).thenDo (joinOrder w w) (before (p+3))).inv.same ?_).weaken (by omega)
  intro x
  have hj : x.2.1.val < 2^(p+3) := (ZMod.val_lt x.2.1).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  change (!decide ((↑x.2.1.val : Word (p+3)).val <
    (↑(x.1.val/2^a * 2^a)+(↑(2^a+2^a/2:ℕ) : Word (p+3))).val)) = _
  rw [left_end h,ZMod.val_natCast,Nat.mod_eq_of_lt hj]
  exact Bool.eq_iff_iff.mpr (by simp [skipped])

def validCode (h : 2^a ≤ 2^p) (F : ℕ) (short : Bool) (s t : ℕ) :
    Code (valid (p:=p) (2^a) F short s t) (400000*(p+1)) := by
  let z := Wires.root (Label p)
  let kind := (z.snd.snd.fst.flag.meet z.snd.snd.snd.flag).inv
  let x := z.fst.project (wordOrder p) (ltConst p s)
  let y := z.snd.fst.project (wordOrder p) (ltConst p t)
  exact ((((kind.meet x).meet y).meet ((skippedCode h).meet (localCode p F short)))).weaken
    (by omega)

theorem width_ok (h : Aligned.Ready c p) : 2^Dyadic.exponent p ≤ 2^p :=
  (Nat.le_of_dvd (by positivity) (Aligned.word_divides h)).trans
    (Nat.pow_le_pow_right (by decide) (by have := h.localSize;omega))

theorem lower (short : Bool) {x : Label p}
    (h : valid (Dyadic.wordWidth p) F short s t x = true) : 128*p ≤ distance x := by
  have hv := valid_gap (by unfold Dyadic.wordWidth;positivity) h
  have hu := (Dyadic.word_range p).1
  rw [←pow_succ',Nat.clog_pow _ _ (by decide)] at hu
  omega

theorem distant {x : Label p} (h : valid q F false s t x = true) : F < distance x := by
  simp [valid,member] at h
  exact h.2.2

end Probes

end UnitaryQFT.Preprocessing.Wired
