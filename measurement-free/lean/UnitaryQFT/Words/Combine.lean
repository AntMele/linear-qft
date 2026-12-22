import UnitaryQFT.Words.Layout

/-! Join two Fourier transforms with one diagonal layer. The layout change is exact, so only the three supplied error bounds contribute. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Words

open Twirl Layer Outer Calibration
variable {A B D I : Type} {m n p a b w h s k r g j : ℕ} {d e : ℝ}


abbrev Rows (r a : ℕ) := Fin r → Word a
abbrev Pair (r a b : ℕ) := Fin r → Word a × Word b
noncomputable def phase (a b : ℕ) : Sq (Word a × Word b) :=
  diagonal (Function.uncurry Blocks.full)

def second (c : Circuit (Rows r b)) (a : ℕ) : Circuit (Pair r a b) :=
  rowView (rowLeft c (Word a)) (Equiv.sumComm (Fin b) (Fin a))

theorem second_ok {c : Circuit (Rows r b)} (a : ℕ)
    (hc : Close c (copies r (qft b)) d) :
    Close (second c a) (copies r (onRight (Word a) (qft b))) d :=
  rowView_has (rowLeft_has hc (Word a)) (Equiv.prodComm _ _) _
    (by rintro x (i|i) <;> rfl)

variable {u : Circuit (Rows r a)} {v : Circuit (Pair r a b)} {z : Circuit (Rows r b)}
  {δ : ℝ}

def combine (u : Circuit (Rows r a)) (v : Circuit (Pair r a b)) (z : Circuit (Rows r b)) :
    Circuit (Rows r (a+b)) :=
  seq (rowView (seq (seq (rowLeft u (Word b)) v) (second z a)) (inputPins a b))
    (repeatAt r (reversePair a b))

theorem combine_size (hu : Size u g) (hv : Size v k) (hz : Size z j) :
    Size (combine u v z) (g+k+j+r*(25*(a+b))) :=
  (((((hu.left _).view _).seq hv).seq (((hz.left _).view _).view _)).view _).seq
    (Layer.repeat_size (shuffle_size (wordOrder (a+b)) _ _) r)

theorem combine_ok (hu : Close u (copies r (qft a)) d)
    (hv : Close v (copies r (phase a b)) δ) (hz : Close z (copies r (qft b)) e) :
    Close (combine u v z) (copies r (qft (a+b))) (d+δ+e) := by
  have ha := (qft_iso a).onLeft (Word b)
  have hc : IsIso (phase a b) := diagonal_iso fun _ => Blocks.norm_full _ _
  have hx := Layer.step (Layer.step (rowLeft_has hu (Word b)) hv ha)
    (second_ok a hz) (hc.mul ha)
  have hr := rowView_has hx (joinEquiv a b).symm (inputPins a b) (by
    intro x i
    rw [←input_bits _ i,Equiv.apply_symm_apply])
  have ht := Layer.step hr (exact_rows (reversePair_ok a b) r)
    (((qft_iso b).onRight _).mul (hc.mul ha) |>.coords _ _)
  rw [reorder_eq, add_zero] at ht
  rw [Blocks.exact_step]
  exact ht

end Words

end UnitaryQFT.Preprocessing.Wired
