import UnitaryQFT.Amplifier.Physical
import UnitaryQFT.Amplifier.Cuts

/-! On the low or high part of a word, data and scratch occupy separate intervals. A scratch wire can consequently be reused in each of the three passes. -/
namespace UnitaryQFT.Preprocessing.Amplifier
open LinearQFT LinearQFT.Circuit Matrix Listing Listing.Control

open LinearQFT.Blocks
open LinearQFT.Compiler
variable {n w v : ℕ}

def below (w : ℕ) (gs : List (Gate (n+v))) :=
  gs.map (Gate.relocate (skip n w (by omega : n+w+v = n+v+w)))

def above (n : ℕ) (gs : List (Gate (w+v))) :=
  gs.map (Gate.relocate (skip 0 n (by omega : n+w+v = w+v+n)))

theorem below_spec (w : ℕ) {gs : List (Gate (n+v))} {V : Sq (Word n)}
    (h : Acts gs (line v) (line v) V 0) :
    let f := line v ∘ packOut n w
    Acts (below (n:=n) (v:=v) w gs) f f (onLeft V (Word w)) 0 := by
  have hh := h.left le_rfl (inserted (o:=n) (by omega : n+w+v = n+v+w) (by omega))
  simpa only [below,Function.comp_def,Amplifier.low_read] using hh

theorem above_spec (n : ℕ) {gs : List (Gate (w+v))} {V : Sq (Word w)}
    (h : Acts gs (line v) (line v) V 0) :
    let f := line v ∘ packOut n w
    Acts (above (w:=w) (v:=v) n gs) f f (onRight (Word n) V) 0 := by
  have hh := h.right le_rfl (inserted (o:=0) (by omega : n+w+v = w+v+n) (by omega))
  simpa only [above,Function.comp_def,Amplifier.high_read] using hh

theorem more_spec (gs : List (Gate n)) (v : ℕ) :
    Acts (more v gs) (line v) (line v) (whole (bitsEquiv n) gs) 0 := by
  simpa only [Function.comp_def,pad_line] using add_space (bitsEquiv n) gs v

theorem sign_spec (w : ℕ) (b : Bool) :
    Acts (compareSign w true b (fun _ => false)) (line (w+1)) (line (w+1))
      (diagonal (fun y : Word w => sign b (decide (y = 0)))) 0 := by
  have h := compareMatrix true b (fun _ => false)
    (show 0 < 2^w by positivity) (by simp)
  have he (y : Word w) : initial true y.val 0 = decide (y = 0) := by
    simp [initial]
  simpa only [exact_iff,he] using h

def calibratedSign (m : ℕ) :=
  let a := thresholdBits m
  compareSign m false true (fun i => (a[i]?).getD false)

theorem calibrated_spec (m : ℕ) :
    Acts (calibratedSign m) (line (m+1)) (line (m+1))
      (diagonal (Sign.flip (w:=m) (Sign.round m factor))) 0 := by
  have h := compareMatrix false true (fun i => ((thresholdBits m)[i]?).getD false)
    (lt_unit m) (fun i _ => cut m i)
  have he (y : Word m) :
      sign true (initial false y.val (Sign.round m factor)) =
        Sign.flip (Sign.round m factor) y := by
    by_cases h : y.val < Sign.round m factor <;> simp [h,initial,Sign.flip,sign]
  simpa only [calibratedSign,exact_iff,he] using h

end UnitaryQFT.Preprocessing.Amplifier
