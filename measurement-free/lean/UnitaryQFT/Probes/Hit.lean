import UnitaryQFT.Probes.Lookup

/-! A slot contributes its sign on the input side only. Repeating the validity check on the output side lets either side reject an out-of-range address before using its bit. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Probes

open BitPairs BitPlans BitPlans.Code Order Routing Drawing
variable {p q b a w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}


structure Window (p : ℕ) where
  short : Bool
  s : ℕ
  t : ℕ

namespace Window
variable (W : Window p)
def allows (x : Label p) := valid (Dyadic.wordWidth p) (cut p) W.short W.s W.t x

noncomputable def factor (pre : Bool) (x : Label p) (y : Bool) : ℂ :=
  if W.allows x && y then (if pre then BitPairs.sign x.2.2 else 1) else 0

noncomputable def ask (pre : Bool) (X : Streams) (x : Label p) := W.factor pre x (probe pre X x)

noncomputable def effect (X Y : Streams) (x : Label p) :=
  ticket (Dyadic.wordWidth p) (cut p) W.short W.s W.t X Y x

theorem norm_ask (pre : Bool) (X : Streams) (x : Label p) : ‖W.ask pre X x‖ ≤ 1 := by
  unfold ask factor
  split
  · split <;> simp [sign_unit]
  · simp

theorem nonzero {pre : Bool} {X : Streams} {x : Label p} (h : W.ask pre X x ≠ 0) :
    W.allows x = true := by
  by_contra hv
  simp [ask,factor,hv] at h

theorem split (X Y : Streams) (x : Label p) :
    W.ask true X x * W.ask false Y x / 2^distance x = W.effect X Y x := by
  simp only [ask,probe,address,if_true,Bool.false_eq_true,if_false,effect,ticket,
    BitPairs.pair,factor,allows]
  split_ifs <;> simp_all
  ring

abbrev Cell (p : ℕ) := (Bool × Label p) × Bool
def cellPins (p : ℕ) :=
  joinOrder (joinOrder boolOrder (labelPins p)) boolOrder

noncomputable def cell (pre : Bool) (z : Cell p) : ℂ :=
  if z.1.1 then W.factor pre z.1.2 z.2 else 1

def cellBlock (h : Aligned.Ready c p) (pre : Bool) :
    Block (W.cell pre) (10000000*(p+1)) := by
  let z := Wires.root (Cell p)
  let a := z.fst.fst.flag
  let b := z.fst.snd
  let v := b.project (labelPins p) (validCode (width_ok h) (cut p) W.short W.s W.t)
  let fail := a.meet (v.meet z.snd.flag).inv
  let turn := a.meet (fixed pre _)
  let minus := turn.meet b.snd.snd.fst.flag
  refine ((Block.flags _ ((fail.both minus).both turn)).same ?_).bound (by omega)
  rintro ⟨⟨active,x⟩,y⟩
  change Series.flagAmp ((active && !(W.allows x && y),active && pre && x.2.2.1),
    active && pre) = if active then W.factor pre x y else 1
  cases active <;> cases pre <;> cases hx : W.allows x && y <;>
    cases hy : x.2.2.1 <;> simp [factor,hx,hy,Series.flagAmp,Encoding.sign,BitPairs.sign]

end Window

end Probes

end UnitaryQFT.Preprocessing.Wired
